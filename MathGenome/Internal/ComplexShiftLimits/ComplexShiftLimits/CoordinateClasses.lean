import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.CoordinateClasses
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.RawCoordinates
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FiniteCoset
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LocalRatio
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ComplexAsMask
import Batteries.Tactic.OpenPrivate

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace ComplexShiftLimits.CoordinateClasses

noncomputable section

open private selfModulusEq from MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.RawCoordinates

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open ShiftSpec (Path Phase)
open ResidueSpec (ProfiniteInt ModelCharacter translate)
open PhaseModelSpec (PhaseModelData)
open RadialSpec (RadialLogWeights)
open TopCoordinatesSpec (binomialPhase topCoefficient)
open CoordinateClassesSpec (coordinateShiftStatement coefficientShiftStatement
  representativesStatement coordinateRelationStatement coordinateClassCodeStatement
  coordinateObservationStatement)

abbrev phaseCoordinateMeasurableSpace := CoordinateClassesSpec.phaseCoordinateMeasurableSpace
attribute [local instance] CoordinateClassesSpec.phaseCoordinateMeasurableSpace
abbrev updateCoefficients := @CoordinateClassesSpec.updateCoefficients
abbrev updatePhase := CoordinateClassesSpec.updatePhase
abbrev coordinateShift := @CoordinateClassesSpec.coordinateShift
abbrev coordinateTop := CoordinateClassesSpec.coordinateTop

theorem coefficientShift : coefficientShiftStatement := by
  intro k A h
  exact (congrFun (binomialPhaseShift k A) h).symm

theorem representatives : representativesStatement := by
  intro B k χ w z z' P P' n hn
  unfold RawCoordinatesSpec.phaseCoordinatesRelated
  dsimp only
  simp only [Int.cast_add, hn]

-- The finite modulus records precisely the bad coordinates used by the congruence test.
private theorem comparisonResidue_add {B : Set Nat.Primes} {k : ℕ} {χ : ModelCharacter}
    (z z' : BadResidueCoordinates B χ.level) :
    selfComparisonResidue k χ (z + z') =
      selfComparisonResidue k χ z + selfComparisonResidue k χ z' := by
  unfold selfComparisonResidue RawCoordinatesSpec.selfComparisonResidue
    RawCoordinatesSpec.liveCoordinateResidue
  rw [← map_add, ← map_add]
  rfl

private theorem comparisonResidue_one {B : Set Nat.Primes} {k : ℕ} {χ : ModelCharacter} :
    selfComparisonResidue k χ (1 : BadResidueCoordinates B χ.level) = 1 := by
  unfold selfComparisonResidue RawCoordinatesSpec.selfComparisonResidue
    RawCoordinatesSpec.liveCoordinateResidue
  change (ZMod.ringEquivCongr (selfModulusEq B k χ)) ((liveCoordinateCRT B k χ.level).symm 1) = 1
  rw [map_one, map_one]

private theorem comparisonResidue_reduce {B : Set Nat.Primes} {k : ℕ} {χ : ModelCharacter}
    (z : BadResidueCoordinates B χ.level) {p : Nat.Primes}
    (hp : p ∈ liveModulusPrimes B k χ.level) :
    (ZMod.cast (selfComparisonResidue k χ z) : ZMod p.val) =
      ZMod.cast (z ⟨p, ((memLiveModulusPrimes B k χ.level p).1 hp).1⟩) := by
  let m := p.val ^ badPrimeExponent χ.level p
  let L := comparisonModulus B k χ χ
  let E := (ZMod.ringEquivCongr (selfModulusEq B k χ)).symm.trans
    (liveCoordinateCRT B k χ.level)
  have hm : p.val ∣ m := dvd_pow_self _ (by simp [badPrimeExponent, RawCoordinatesSpec.badPrimeExponent])
  let ev := Pi.evalRingHom (fun u : liveModulusPrimes B k χ.level =>
    ZMod (u.val.val ^ badPrimeExponent χ.level u.val)) ⟨p, hp⟩
  have hd' : m ∣ (liveModulus B k χ.level : ℕ) :=
    Finset.dvd_prod_of_mem (fun p => p.val ^ badPrimeExponent χ.level p) hp
  have hd : p.val ∣ (L : ℕ) := by
    change p.val ∣ (comparisonModulus B k χ χ : ℕ)
    rw [← selfModulusEq B k χ]
    exact hm.trans hd'
  have he : ZMod.castHom hd (ZMod p.val) =
      (ZMod.castHom hm (ZMod p.val)).comp (ev.comp E.toRingHom) := RingHom.ext_zmod _ _
  change (ZMod.castHom hd (ZMod p.val)) (selfComparisonResidue k χ z) = _
  rw [he]
  change ZMod.cast (E (selfComparisonResidue k χ z) ⟨p, hp⟩) = _
  simp [E, selfComparisonResidue, RawCoordinatesSpec.selfComparisonResidue,
    RawCoordinatesSpec.liveCoordinateResidue]

private theorem allowed_difference {B : Set Nat.Primes} {k : ℕ} {χ : ModelCharacter}
    {z z' : BadResidueCoordinates B χ.level} (hz : SameBadPrimeResidues z z') :
    IsAllowedDisplacement (comparisonModulus B k χ χ)
      (selfComparisonResidue k χ z' - selfComparisonResidue k χ z) := by
  intro p hp
  have hd : p.val ∣ (liveModulus B k χ.level : ℕ) := by
    rwa [selfModulusEq B k χ]
  have hh := (primeDvdLiveModulus B k χ.level p).1 hd
  change (ZMod.castHom hp (ZMod p.val)) (_ - _) = 0
  rw [map_sub]
  change ZMod.cast (selfComparisonResidue k χ z') - ZMod.cast (selfComparisonResidue k χ z) = 0
  rw [comparisonResidue_reduce z' hh, comparisonResidue_reduce z hh, hz, sub_self]

open private unit_iff_prime_reductions comparisonCentre_self from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FiniteCoset

private theorem unit_iff_shifted_bad {B : Set Nat.Primes} {k : ℕ} {χ : ModelCharacter}
    {z z' : BadResidueCoordinates B χ.level} (hz : SameBadPrimeResidues z z') (h : ℤ) :
    IsUnit (selfComparisonResidue k χ z + (h : ZMod (comparisonModulus B k χ χ : ℕ))) ↔ IsUnit (selfComparisonResidue k χ z' + (h : ZMod (comparisonModulus B k χ χ : ℕ))) := by
  let L := comparisonModulus B k χ χ
  letI : NeZero (L : ℕ) := ⟨L.ne_zero⟩
  have hu (x : ZMod (L : ℕ)) : IsUnit x ↔
      ∀ p : Nat.Primes, p.val ∣ (L : ℕ) → (ZMod.cast x : ZMod p.val) ≠ 0 := by
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective x
    rw [unit_iff_prime_reductions]
    exact forall_congr' fun p => forall_congr' fun hp => by rw [ZMod.cast_intCast hp]
  rw [hu, hu]
  have hd := allowed_difference (k := k) hz
  refine forall_congr' fun p => forall_congr' fun hp => ?_
  have he : (ZMod.castHom hp (ZMod p.val)) (selfComparisonResidue k χ z') =
      (ZMod.castHom hp (ZMod p.val)) (selfComparisonResidue k χ z) := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact hd p hp
  change (ZMod.castHom hp (ZMod p.val)) (_ + _) ≠ 0 ↔
    (ZMod.castHom hp (ZMod p.val)) (_ + _) ≠ 0
  rw [map_add, map_add, he]

private def badCharacter {B : Set Nat.Primes} {k : ℕ} (χ : ModelCharacter)
    (x : ZMod (comparisonModulus B k χ χ : ℕ)) : Circle :=
  ∏ p ∈ liveModulusPrimes B k (χ.level.lcm χ.level),
    residuePrimeCharacter χ p (L := comparisonModulus B k χ χ) x

private theorem phaseRelated_iff {B : Set Nat.Primes} {k : ℕ} {χ : ModelCharacter} {w : Phase}
    {z z' : BadResidueCoordinates B χ.level} {P P' : Path Circle} :
    phaseCoordinatesRelated k χ w z z' P P' ↔
      SameBadPrimeResidues z z' ∧
      ∀ h : ℤ, IsUnit (selfComparisonResidue k χ z + (h : ZMod (comparisonModulus B k χ χ : ℕ))) →
        P h * badCharacter χ (selfComparisonResidue k χ z + (h : ZMod (comparisonModulus B k χ χ : ℕ))) =
          P' h * badCharacter χ (selfComparisonResidue k χ z' + (h : ZMod (comparisonModulus B k χ χ : ℕ))) := by
  unfold phaseCoordinatesRelated RawCoordinatesSpec.phaseCoordinatesRelated
  dsimp only
  apply and_congr_right
  intro _
  apply forall_congr'
  intro h
  apply imp_congr_right
  intro _
  unfold CosetTestSpec.comparisonRatio
  have hc : CosetTestSpec.comparisonCentre B χ χ w w = 1 := comparisonCentre_self B χ w
  rw [hc, one_mul, Finset.prod_div_distrib]
  have he : selfComparisonResidue k χ z + (h : ZMod (comparisonModulus B k χ χ : ℕ)) +
      (selfComparisonResidue k χ z' - selfComparisonResidue k χ z) =
        selfComparisonResidue k χ z' + h := by abel
  rw [he]
  change P' h / P h = badCharacter χ (selfComparisonResidue k χ z + (h : ZMod (comparisonModulus B k χ χ : ℕ))) /
    badCharacter χ (selfComparisonResidue k χ z' + (h : ZMod (comparisonModulus B k χ χ : ℕ))) ↔ _
  rw [div_eq_div_iff_mul_eq_mul, mul_comm _ (P h), eq_comm]

private theorem phaseRelated_equiv {B : Set Nat.Primes} (k : ℕ) (χ : ModelCharacter) (w : Phase) :
    Equivalence (fun x y : BadResidueCoordinates B χ.level × Path Circle =>
      phaseCoordinatesRelated k χ w x.1 y.1 x.2 y.2) := by
  constructor
  · intro x
    exact phaseRelated_iff.2 ⟨fun _ => rfl, fun _ _ => rfl⟩
  · intro x y h
    obtain ⟨hm, hp⟩ := phaseRelated_iff.1 h
    exact phaseRelated_iff.2 ⟨fun p => (hm p).symm, fun j hj =>
      (hp j ((unit_iff_shifted_bad hm j).2 hj)).symm⟩
  · intro x y z hxy hyz
    obtain ⟨hm, hp⟩ := phaseRelated_iff.1 hxy
    obtain ⟨hn, hq⟩ := phaseRelated_iff.1 hyz
    exact phaseRelated_iff.2 ⟨fun p => (hm p).trans (hn p), fun j hj =>
      (hp j hj).trans (hq j ((unit_iff_shifted_bad hm j).1 hj))⟩

private theorem phaseRelated_shift {B : Set Nat.Primes} (k : ℕ) (χ : ModelCharacter)
    (w : Phase) (z z' : BadResidueCoordinates B χ.level) (P P' : Path Circle) :
    phaseCoordinatesRelated k χ w (z + 1) (z' + 1)
        (fun h => P (h + 1)) (fun h => P' (h + 1)) ↔
      phaseCoordinatesRelated k χ w z z' P P' := by
  simp only [phaseRelated_iff, comparisonResidue_add, comparisonResidue_one]
  have hm : SameBadPrimeResidues (z + 1) (z' + 1) ↔ SameBadPrimeResidues z z' := by
    apply forall_congr'
    intro p
    have hd : p.val.val ∣ p.val.val ^ badPrimeExponent χ.level p.val :=
      dvd_pow_self _ (by simp [badPrimeExponent, RawCoordinatesSpec.badPrimeExponent])
    change (ZMod.castHom hd (ZMod p.val.val)) (z p + 1) =
      (ZMod.castHom hd (ZMod p.val.val)) (z' p + 1) ↔
      (ZMod.castHom hd (ZMod p.val.val)) (z p) = (ZMod.castHom hd (ZMod p.val.val)) (z' p)
    simp only [map_add, add_right_cancel_iff]
  rw [hm]
  apply and_congr_right
  intro _
  have he (x : ZMod (comparisonModulus B k χ χ : ℕ)) (h : ℤ) :
      x + 1 + h = x + ((h + 1 : ℤ) : ZMod (comparisonModulus B k χ χ : ℕ)) := by
    push_cast
    abel
  simp only [he]
  constructor
  · intro h j
    have hj : j - 1 + 1 = j := by omega
    simpa only [hj] using h (j - 1)
  · intro h j
    exact h (j + 1)


private theorem measurable_comparisonResidue {B : Set Nat.Primes} (k : ℕ) (χ : ModelCharacter) :
    Measurable (selfComparisonResidue (B := B) k χ) := by
  unfold selfComparisonResidue RawCoordinatesSpec.selfComparisonResidue
    RawCoordinatesSpec.liveCoordinateResidue
  exact (measurable_of_countable _).comp
    ((measurable_of_countable _).comp (Measurable.of_eval fun _ => measurable_pi_apply _))

private theorem measurable_binomialPhase (k : ℕ) :
    Measurable (binomialPhase (k := k)) := by
  apply Measurable.of_eval
  intro h
  exact Finset.measurable_fun_prod _ fun j _ =>
    (continuous_zpow _).measurable.comp (measurable_pi_apply j)

private theorem measurableSet_phaseRelated {X : Type*} [MeasurableSpace X]
    {B : Set Nat.Primes} {k : ℕ} {χ : ModelCharacter} {w : Phase}
    {z z' : X → BadResidueCoordinates B χ.level} {P P' : X → Path Circle}
    (hz : Measurable z) (hz' : Measurable z') (hP : Measurable P) (hP' : Measurable P') :
    MeasurableSet {x | phaseCoordinatesRelated k χ w (z x) (z' x) (P x) (P' x)} := by
  simp only [phaseRelated_iff]
  apply MeasurableSet.inter
  · change MeasurableSet {x | ∀ p : B, (ZMod.cast (z x p) : ZMod p.val.val) = ZMod.cast (z' x p)}
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun p =>
      measurableSet_eq_fun ((measurable_of_countable _).comp ((measurable_pi_apply p).comp hz))
        ((measurable_of_countable _).comp ((measurable_pi_apply p).comp hz'))
  · change MeasurableSet {x | ∀ h : ℤ, _}
    rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro h
    let L := comparisonModulus B k χ χ
    let u (v : ZMod (L : ℕ)) := v + (h : ZMod (L : ℕ))
    have hx : Measurable (fun x => u (selfComparisonResidue k χ (z x))) :=
      (measurable_of_countable u).comp ((measurable_comparisonResidue k χ).comp hz)
    have hx' : Measurable (fun x => u (selfComparisonResidue k χ (z' x))) :=
      (measurable_of_countable u).comp ((measurable_comparisonResidue k χ).comp hz')
    have hχ : Measurable (badCharacter (B := B) (k := k) χ) :=
      measurable_of_countable (badCharacter χ)
    have hu : MeasurableSet {v : ZMod (L : ℕ) | IsUnit v} := MeasurableSet.of_discrete
    exact (hu.preimage hx).imp
      (measurableSet_eq_fun
        (((measurable_pi_apply h).comp hP).mul (hχ.comp hx))
        (((measurable_pi_apply h).comp hP').mul (hχ.comp hx')))


private theorem nonModulus_badExponent {B : Set Nat.Primes} {k : ℕ} {χ : ModelCharacter}
    (p : B) (hp : p.val ∉ liveModulusPrimes B k χ.level) :
    badPrimeExponent χ.level p.val = 1 := by
  have hq : ¬ p.val.val ∣ (χ.level : ℕ) :=
    fun hd => hp ((memLiveModulusPrimes B k χ.level p.val).2 ⟨p.prop, Or.inl hd⟩)
  simp [badPrimeExponent, RawCoordinatesSpec.badPrimeExponent, Nat.factorization_eq_zero_of_not_dvd hq]

private theorem badCoordinate_eq_of_same {B : Set Nat.Primes} {k : ℕ} {χ : ModelCharacter}
    {z z' : BadResidueCoordinates B χ.level}
    (hm : SameBadPrimeResidues z z') {p : B}
    (hp : p.val ∉ liveModulusPrimes B k χ.level) : z p = z' p := by
  have hex := nonModulus_badExponent (χ := χ) p hp
  have hn : p.val.val ^ badPrimeExponent χ.level p.val = p.val.val := by simp [hex]
  have hd : p.val.val ∣ p.val.val ^ badPrimeExponent χ.level p.val := by
    conv_rhs => rw [hn]
  have hf : ZMod.castHom hd (ZMod p.val.val) = (ZMod.ringEquivCongr hn).toRingHom :=
    RingHom.ext_zmod _ _
  apply (ZMod.ringEquivCongr hn).injective
  change (ZMod.ringEquivCongr hn).toRingHom (z p) = (ZMod.ringEquivCongr hn).toRingHom (z' p)
  rw [← hf]
  exact hm p

open private phaseDifference_mul phaseDifference_inv phasePolynomial_translate from
  MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FiniteCoset

private theorem related_candidate {B : Set Nat.Primes} {k : ℕ} {χ : ModelCharacter} {w : Phase}
    {z z' : BadResidueCoordinates B χ.level} {A A' : Fin (k + 1) → Circle}
    (hr : phaseCoordinatesRelated k χ w z z' (binomialPhase A) (binomialPhase A'))
    {n : ℤ} (hn : (n : ZMod (comparisonModulus B k χ χ : ℕ)) = selfComparisonResidue k χ z) :
    (selfComparisonResidue k χ z' - selfComparisonResidue k χ z,
        fun i : ℤ => binomialPhase A' (i - n) / binomialPhase A (i - n)) ∈
      comparisonCandidates B k χ χ w w := by
  obtain ⟨hm, h⟩ := (representatives B k χ w z z' _ _ n hn).1 hr
  refine ⟨allowed_difference hm, ?_, ?_⟩
  · have hP : TopCoordinatesSpec.IsPhasePolynomial k (binomialPhase A' / binomialPhase A) := by
      change iteratedPhaseDifference (k + 1) (binomialPhase A' / binomialPhase A) = 1
      rw [div_eq_mul_inv, phaseDifference_mul, phaseDifference_inv,
        show iteratedPhaseDifference (k + 1) (binomialPhase A) = 1 from
          (binomialPhaseCoordinates k A).1,
        show iteratedPhaseDifference (k + 1) (binomialPhase A') = 1 from
          (binomialPhaseCoordinates k A').1, inv_one, mul_one]
    have ht := (phasePolynomial_translate hP (-n)).1
    simpa only [sub_eq_add_neg, Pi.div_apply] using ht
  · intro i hi
    have he : n + (i - n) = i := by omega
    simpa only [he] using h (i - n) (by simpa only [he] using hi)

private theorem measurable_updateCoefficients (k : ℕ) :
    Measurable (updateCoefficients (k := k)) := by
  apply Measurable.of_eval
  intro j
  by_cases hj : j.val < k
  · simpa only [updateCoefficients, CoordinateClassesSpec.updateCoefficients, dite_eq_left hj] using
      (show Measurable (fun A : Fin (k + 1) → Circle =>
        A j * A ⟨j.val + 1, Nat.succ_lt_succ hj⟩) from
        (measurable_pi_apply j).mul (measurable_pi_apply _))
  · simpa only [updateCoefficients, CoordinateClassesSpec.updateCoefficients, dite_eq_right hj] using
      (measurable_pi_apply j : Measurable (fun A : Fin (k + 1) → Circle => A j))

private theorem residueProjection_translate {B : Set Nat.Primes} (a : RadialLogWeights B)
    (phase : PhaseModelData) (z : ProfiniteInt) :
    rawResidueProjection a phase (translate 1 z) = rawResidueProjection a phase z + 1 := by
  apply Prod.ext
  · funext p
    change z p.val.val + (ResidueSpec.diagonal 1) p.val.val = z p.val.val + 1
    simp [ResidueSpec.diagonal]
  · funext p
    change LocalUniformity.Compatible.residue _ _ (z p.val + ResidueSpec.diagonal 1 p.val) =
      LocalUniformity.Compatible.residue _ _ (z p.val) + 1
    rw [map_add]
    simp [ResidueSpec.diagonal]

private theorem measurable_coordinateShift {B : Set Nat.Primes} (a : RadialLogWeights B)
    (phase : PhaseModelData) :
    Measurable (coordinateShift (a := a) (phase := phase)) := by
  have hgood : Measurable (fun C : RawCoordinates a phase => C.1.1 + 1) := by
    apply Measurable.of_eval
    intro p
    exact ((measurable_pi_apply p).comp measurable_fst.fst).add measurable_const
  have hbad : Measurable (fun C : RawCoordinates a phase => C.1.2 + 1) := by
    apply Measurable.of_eval
    intro p
    exact (measurable_of_countable (fun x : ZMod (p.val.val ^ badPrimeExponent (coordinateConductor phase) p.val) => x + 1)).comp
      ((measurable_pi_apply p).comp measurable_fst.snd)
  refine (hgood.prodMk hbad).prodMk ?_
  cases phase with
  | haar => exact measurable_snd
  | fixed => exact (measurable_updateCoefficients _).comp measurable_snd
  | moving => exact (measurable_updateCoefficients _).comp measurable_snd

theorem coordinateShiftLaws : coordinateShiftStatement := by
  intro B a phase
  refine ⟨measurable_coordinateShift a phase, ?_, ?_, ?_⟩
  · intro z A
    exact Prod.ext (residueProjection_translate a phase z).symm rfl
  · intro C
    cases phase with
    | haar => rfl
    | fixed => rfl
    | moving r χ w d β ρ =>
      let k := coordinateDegree (.moving r χ w d β ρ)
      change some (updateCoefficients C.2 (Fin.last k)) = some (C.2 (Fin.last k))
      have hlast : ¬ (Fin.last k).val < k := Nat.lt_irrefl _
      change some (CoordinateClassesSpec.updateCoefficients (k := k) C.2 (Fin.last k)) = _
      simp only [CoordinateClassesSpec.updateCoefficients, dite_eq_right hlast]
  · intro C C'
    cases phase with
    | haar =>
        change (C.1 + 1, C.2) = (C'.1 + 1, C'.2) ↔ C = C'
        simp only [add_right_cancel_iff, Prod.ext_iff]
    | fixed r χ w t η =>
        change (_ + 1 = _ + 1 ∧ phaseCoordinatesRelated 0 χ w (_ + 1) (_ + 1)
          (binomialPhase (updateCoefficients C.2)) (binomialPhase (updateCoefficients C'.2))) ↔ _
        rw [add_right_cancel_iff]
        simp only [show ∀ A : Fin (0 + 1) → Circle, binomialPhase (updateCoefficients A) =
          fun h => binomialPhase A (h + 1) from fun A => funext (coefficientShift 0 A)]
        rw [phaseRelated_shift]
        rfl
    | moving r χ w d β ρ =>
        let k := coordinateDegree (.moving r χ w d β ρ)
        change (_ + 1 = _ + 1 ∧ phaseCoordinatesRelated k χ w (_ + 1) (_ + 1)
          (binomialPhase (updateCoefficients C.2)) (binomialPhase (updateCoefficients C'.2))) ↔ _
        rw [add_right_cancel_iff]
        simp only [show ∀ A : Fin (k + 1) → Circle, binomialPhase (updateCoefficients A) =
          fun h => binomialPhase A (h + 1) from fun A => funext (coefficientShift k A)]
        rw [phaseRelated_shift]
        rfl

private def comparisonCRT {B : Set Nat.Primes} (k : ℕ) (χ : ModelCharacter) :=
  (ZMod.ringEquivCongr (selfModulusEq B k χ)).symm.trans (liveCoordinateCRT B k χ.level)

private def replaceBad {B : Set Nat.Primes} {k : ℕ} {χ : ModelCharacter}
    (z : BadResidueCoordinates B χ.level) (s : ZMod (comparisonModulus B k χ χ : ℕ)) :
    BadResidueCoordinates B χ.level :=
  fun p => if hp : p.val ∈ liveModulusPrimes B k χ.level then comparisonCRT k χ s ⟨p.val, hp⟩
    else z p

private theorem replaceBad_eq {B : Set Nat.Primes} {k : ℕ} {χ : ModelCharacter}
    {z z' : BadResidueCoordinates B χ.level} (h : SameBadPrimeResidues z z') :
    replaceBad z (selfComparisonResidue k χ z') = z' := by
  funext p
  unfold replaceBad
  by_cases hp : p.val ∈ liveModulusPrimes B k χ.level
  · rw [dite_eq_left hp]
    simp [comparisonCRT, selfComparisonResidue, RawCoordinatesSpec.selfComparisonResidue,
      RawCoordinatesSpec.liveCoordinateResidue]
  · rw [dite_eq_right hp]
    exact badCoordinate_eq_of_same h hp

private theorem measurable_leadingDifference (j : ℕ) :
    Measurable (leadingDifference j) := by
  have hdiff : Measurable TopCoordinatesSpec.unitPhaseDifference := by
    apply Measurable.of_eval
    intro h
    exact (measurable_pi_apply (h + 1)).div (measurable_pi_apply h)
  exact (measurable_pi_apply (0 : ℤ)).comp (hdiff.iterate j)

-- The finite candidates reconstruct the bad residues and all binomial coefficients.
private theorem enum_phase {G : Type*} [MeasurableSpace G]
    {B : Set Nat.Primes} (k : ℕ) (χ : ModelCharacter) (w : Phase) :
    let X := (G × BadResidueCoordinates B χ.level) × (Fin (k + 1) → Circle)
    let R (C C' : X) := C.1.1 = C'.1.1 ∧
      phaseCoordinatesRelated k χ w C.1.2 C'.1.2 (binomialPhase C.2) (binomialPhase C'.2)
    ∃ (I : Type) (_ : Finite I) (f : I → X → X),
      (∀ i, Measurable (f i)) ∧ ∀ C C', R C C' → ∃ i, f i C = C' := by
  classical
  intro X R
  let L := comparisonModulus B k χ χ
  letI : NeZero (L : ℕ) := ⟨L.ne_zero⟩
  let I := ZMod (L : ℕ) × comparisonCandidates B k χ χ w w
  letI : Finite (comparisonCandidates B k χ χ w w) :=
    (comparisonCandidatesFinite B k χ χ w w).to_subtype
  let f (i : I) (C : X) : X :=
    ((C.1.1, replaceBad C.1.2 i.1),
      fun j => leadingDifference j.val (fun h =>
        binomialPhase C.2 h * i.2.val.2 ((selfComparisonResidue k χ C.1.2).val + h)))
  refine ⟨I, inferInstance, f, ?_, ?_⟩
  · intro i
    have hm : Measurable (fun C : X => replaceBad C.1.2 i.1) := by
      apply Measurable.of_eval
      intro p
      by_cases hp : p.val ∈ liveModulusPrimes B k χ.level
      · simpa only [replaceBad, dite_eq_left hp] using
          (measurable_const : Measurable (fun _ : X => comparisonCRT k χ i.1 ⟨p.val, hp⟩))
      · simpa only [replaceBad, dite_eq_right hp] using
          (show Measurable (fun C : X => C.1.2 p) from
            (measurable_pi_apply p).comp measurable_fst.snd)
    refine (measurable_fst.fst.prodMk hm).prodMk (Measurable.of_eval fun j => ?_)
    apply (measurable_leadingDifference j.val).comp
    apply Measurable.of_eval
    intro h
    exact ((measurable_pi_apply h).comp ((measurable_binomialPhase k).comp measurable_snd)).mul
      ((measurable_of_countable (fun s : ZMod (L : ℕ) => i.2.val.2 (s.val + h))).comp
        ((measurable_comparisonResidue k χ).comp measurable_fst.snd))
  · intro C C' h
    let s := selfComparisonResidue k χ C.1.2
    let s' := selfComparisonResidue k χ C'.1.2
    have hn : ((s.val : ℤ) : ZMod (L : ℕ)) = s := by simp
    let Q : Path Circle := fun i => binomialPhase C'.2 (i - (s.val : ℤ)) /
      binomialPhase C.2 (i - (s.val : ℤ))
    let q : comparisonCandidates B k χ χ w w :=
      ⟨(s' - s, Q), related_candidate h.2 hn⟩
    have hm := (phaseRelated_iff.1 h.2).1
    refine ⟨(s', q), Prod.ext (Prod.ext h.1 (replaceBad_eq hm)) ?_⟩
    have he (u : ℤ) : (s.val : ℤ) + u - s.val = u := by omega
    have hQ : (fun u : ℤ => binomialPhase C.2 u * Q ((s.val : ℤ) + u)) =
        binomialPhase C'.2 := by
      funext u
      dsimp only [Q]
      rw [he, mul_div_cancel]
    funext j
    change leadingDifference j.val (fun u => binomialPhase C.2 u * Q ((s.val : ℤ) + u)) = C'.2 j
    rw [hQ]
    exact (binomialPhaseCoordinates k C'.2).2 j

private theorem measurableSet_jointPhaseRelated {G : Type*} [MeasurableSpace G] [MeasurableEq G]
    {B : Set Nat.Primes} (k : ℕ) (χ : ModelCharacter) (w : Phase) :
    let X := (G × BadResidueCoordinates B χ.level) × (Fin (k + 1) → Circle)
    MeasurableSet {D : X × X | D.1.1.1 = D.2.1.1 ∧
      phaseCoordinatesRelated k χ w D.1.1.2 D.2.1.2
        (binomialPhase D.1.2) (binomialPhase D.2.2)} := by
  intro X
  exact (measurableSet_eq_fun measurable_fst.fst.fst measurable_snd.fst.fst).inter
    (measurableSet_phaseRelated measurable_fst.fst.snd measurable_snd.fst.snd
      ((measurable_binomialPhase k).comp measurable_fst.snd)
      ((measurable_binomialPhase k).comp measurable_snd.snd))

private theorem jointPhaseRelated_equiv {G : Type*} {B : Set Nat.Primes}
    (k : ℕ) (χ : ModelCharacter) (w : Phase) :
    let X := (G × BadResidueCoordinates B χ.level) × (Fin (k + 1) → Circle)
    Equivalence (fun C C' : X => C.1.1 = C'.1.1 ∧
      phaseCoordinatesRelated k χ w C.1.2 C'.1.2 (binomialPhase C.2) (binomialPhase C'.2)) := by
  intro X
  let E := phaseRelated_equiv (B := B) k χ w
  let f (C : X) : BadResidueCoordinates B χ.level × Path Circle := (C.1.2, binomialPhase C.2)
  refine ⟨fun C => ⟨rfl, E.refl (f C)⟩, ?_, ?_⟩
  · intro x y h
    exact ⟨h.1.symm, @E.symm (f x) (f y) h.2⟩
  · intro x y z h h'
    exact ⟨h.1.trans h'.1, @E.trans (f x) (f y) (f z) h.2 h'.2⟩

private theorem finite_phaseRelated {G : Type*} [MeasurableSpace G]
    {B : Set Nat.Primes} (k : ℕ) (χ : ModelCharacter) (w : Phase) :
    let X := (G × BadResidueCoordinates B χ.level) × (Fin (k + 1) → Circle)
    ∀ C : X, {C' : X | C.1.1 = C'.1.1 ∧
      phaseCoordinatesRelated k χ w C.1.2 C'.1.2 (binomialPhase C.2) (binomialPhase C'.2)}.Finite := by
  intro X C
  obtain ⟨I, hI, f, hf, hen⟩ := enum_phase (G := G) (B := B) k χ w
  exact (Set.finite_range (fun i => f i C)).subset fun _ h =>
    hen _ _ h

private theorem measurableClassRepresentative {X I : Type*} [MeasurableSpace X] [Finite I]
    (R : X → X → Prop) (hR : Equivalence R)
    (e : X → ℝ) (he : Measurable e) (hei : Function.Injective e)
    (f : I → X → X) (hf : ∀ i, Measurable (f i))
    (hr : MeasurableSet {p : X × X | R p.1 p.2})
    (hcover : ∀ x y, R x y → ∃ i, f i x = y) :
    ∃ c : X → X, Measurable c ∧ (∀ x, R x (c x)) ∧ ∀ x y, c x = c y ↔ R x y := by
  classical
  let S (x : X) := {y | R x y}
  have hfin (x) : (S x).Finite :=
    (Set.finite_range (fun i => f i x)).subset fun y hy => hcover x y hy
  have hex (x) : ∃ y ∈ S x, ∀ v ∈ S x, e y ≤ e v :=
    Set.exists_min_image _ _ (hfin x) ⟨x, hR.refl x⟩
  choose c hc hm using hex
  have hmin (x) (v) (hv : R x v) (hmin : ∀ y, R x y → e v ≤ e y) : c x = v :=
    hei (le_antisymm (hm x v hv) (hmin _ (hc x)))
  have hcEq (x y) : c x = c y ↔ R x y := by
    constructor
    · intro h
      exact hR.trans (hc x) (hR.symm (h ▸ hc y))
    · intro h
      exact hmin x (c y) (hR.trans h (hc y)) fun v hv =>
        hm y v (hR.trans (hR.symm h) hv)
  have hrel (i : I) : MeasurableSet {x | R x (f i x)} :=
    hr.preimage (measurable_id.prodMk (hf i))
  have hmset (i : I) : MeasurableSet {x | c x = f i x} := by
    have hEq : {x | c x = f i x} = {x | R x (f i x)} ∩
        ⋂ j : I, {x | R x (f j x) → e (f i x) ≤ e (f j x)} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      constructor
      · intro h
        rw [← h]
        exact ⟨hc x, fun j hj => hm x _ hj⟩
      · intro ⟨h, hj⟩
        exact hmin x _ h fun y hy => by
          obtain ⟨j, rfl⟩ := hcover x y hy
          exact hj j hy
    rw [hEq]
    exact (hrel i).inter (MeasurableSet.iInter fun j =>
      (hrel j).imp (measurableSet_le (he.comp (hf i)) (he.comp (hf j))))
  refine ⟨c, ?_, hc, hcEq⟩
  intro s hs
  have hEq : c ⁻¹' s = ⋃ i : I, {x | c x = f i x} ∩ (f i ⁻¹' s) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := hcover x (c x) (hc x)
      exact ⟨i, hi.symm, hi ▸ hx⟩
    · rintro ⟨i, hi, hx⟩
      exact hi ▸ hx
  rw [hEq]
  exact MeasurableSet.iUnion fun i => (hmset i).inter (hf i hs)

private theorem restrictedClassRepresentative {X I : Type*} [MeasurableSpace X] [Finite I]
    (R : X → X → Prop) (hR : Equivalence R)
    (e : X → ℝ) (he : Measurable e) (hei : Function.Injective e)
    (f : I → X → X) (hf : ∀ i, Measurable (f i))
    (hr : MeasurableSet {p : X × X | R p.1 p.2})
    (hcover : ∀ x y, R x y → ∃ i, f i x = y) {s : Set X} (hs : MeasurableSet s) :
    ∃ c : s → s, Measurable c ∧ (∀ x, R x.val (c x).val) ∧
      ∀ x y, c x = c y ↔ R x.val y.val := by
  classical
  let g (i : I) (x : s) : s := if h : f i x.val ∈ s then ⟨f i x.val, h⟩ else x
  apply measurableClassRepresentative (fun x y : s => R x.val y.val)
    ⟨fun x => hR.refl x.val, fun h => hR.symm h, fun h h' => hR.trans h h'⟩
    (e ∘ Subtype.val) (he.comp measurable_subtype_coe)
    (hei.comp Subtype.val_injective) g
  · intro i
    apply Measurable.subtype_mk
    change Measurable (fun x : s => ((g i x : s) : X))
    have heq : (fun x : s => ((g i x : s) : X)) =
        ((f i ∘ Subtype.val) ⁻¹' s).piecewise (f i ∘ Subtype.val) Subtype.val := by
      funext x
      by_cases hx : f i x.val ∈ s <;> simp [g, Set.piecewise, hx]
    rw [heq]
    exact ((hf i).comp measurable_subtype_coe).piecewise
      (((hf i).comp measurable_subtype_coe) hs) measurable_subtype_coe
  · exact hr.preimage (measurable_fst.subtype_coe.prodMk measurable_snd.subtype_coe)
  · intro x y h
    obtain ⟨i, hi⟩ := hcover x.val y.val h
    have hy : f i x.val ∈ s := hi.symm ▸ y.prop
    exact ⟨i, Subtype.ext (by simpa only [g, dite_eq_left hy] using hi)⟩

private theorem measurableSet_top {G : Type*} [MeasurableSpace G]
    {B : Set Nat.Primes} {q : ℕ+} {k : ℕ} (t : Option Circle) :
    MeasurableSet {C : (G × BadResidueCoordinates B q) × (Fin (k + 1) → Circle) |
      some (topCoefficient C.2) = t} := by
  cases t with
  | none =>
    simp
  | some v =>
    change MeasurableSet {C : (G × BadResidueCoordinates B q) × (Fin (k + 1) → Circle) |
      some (C.2 (Fin.last k)) = some v}
    simp only [Option.some.injEq]
    have hm : Measurable (fun C : (G × BadResidueCoordinates B q) × (Fin (k + 1) → Circle) =>
        C.2 (Fin.last k)) := (measurable_pi_apply (Fin.last k)).comp measurable_snd
    exact hm (measurableSet_singleton v)

private theorem phaseClassCode {G : Type} [MeasurableSpace G] [StandardBorelSpace G]
    {B : Set Nat.Primes} (k : ℕ) (χ : ModelCharacter) (w : Phase) (t : Option Circle) :
    let X := (G × BadResidueCoordinates B χ.level) × (Fin (k + 1) → Circle)
    let R (C C' : X) := C.1.1 = C'.1.1 ∧
      phaseCoordinatesRelated k χ w C.1.2 C'.1.2 (binomialPhase C.2) (binomialPhase C'.2)
    let S := {C : X | some (topCoefficient C.2) = t}
    (∃ c : X → X, Measurable c ∧ (∀ C, R C (c C)) ∧
      ∀ C C', c C = c C' ↔ R C C') ∧
    ∃ c : S → S, Measurable c ∧ (∀ C, R C.val (c C).val) ∧
      ∀ C C', c C = c C' ↔ R C.val C'.val := by
  intro X R S
  letI : StandardBorelSpace X := inferInstance
  obtain ⟨I, hI, f, hf, hcov⟩ := enum_phase (G := G) (B := B) k χ w
  let e := MeasureTheory.embeddingReal X
  have he := MeasureTheory.measurableEmbedding_embeddingReal X
  have hrel : Equivalence R := jointPhaseRelated_equiv (G := G) k χ w
  have hb : MeasurableSet {p : X × X | R p.1 p.2} :=
    measurableSet_jointPhaseRelated (G := G) k χ w
  exact ⟨measurableClassRepresentative R hrel e he.measurable he.injective f hf hb hcov,
    restrictedClassRepresentative R hrel e he.measurable he.injective f hf hb hcov
      (measurableSet_top t)⟩

theorem coordinateRelation : coordinateRelationStatement := by
  intro B a phase
  cases phase with
  | haar =>
      exact ⟨⟨fun _ => rfl, Eq.symm, Eq.trans⟩, measurableSet_eq_fun measurable_fst measurable_snd,
        fun C => by
          change {C' | C = C'}.Finite
          simp only [@eq_comm _ C, Set.ofPred_eq_eq_singleton]
          exact Set.finite_singleton C⟩
  | fixed r χ w t η =>
      exact ⟨jointPhaseRelated_equiv 0 χ w, measurableSet_jointPhaseRelated 0 χ w,
        finite_phaseRelated 0 χ w⟩
  | moving r χ w d β ρ =>
      exact ⟨jointPhaseRelated_equiv _ χ w, measurableSet_jointPhaseRelated _ χ w,
        finite_phaseRelated _ χ w⟩

theorem coordinateClassCode : coordinateClassCodeStatement := by
  intro B a phase t
  cases phase with
  | haar =>
      exact ⟨⟨id, measurable_id, fun _ => rfl, fun _ _ => Iff.rfl⟩,
        ⟨id, measurable_id, fun _ => rfl, fun _ _ => Subtype.ext_iff⟩⟩
  | fixed r χ w u η =>
      exact phaseClassCode 0 χ w t
  | moving r χ w d β ρ =>
      exact phaseClassCode (coordinateDegree (.moving r χ w d β ρ)) χ w t

open Filter
open scoped Topology

open private coordinate_convergence measurable_cutoffUnmaskedRadius from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.RadialSeries

private theorem badProjection_reduce {B : Set Nat.Primes} {a : RadialLogWeights B}
    {phase : PhaseModelData} (z : ProfiniteInt) (p : B) :
    (ZMod.cast ((rawResidueProjection a phase z).2 p) : ZMod p.val.val) =
      ResidueSpec.residue p.val.val z := by
  have hpos : badPrimeExponent (coordinateConductor phase) p.val ≠ 0 := by
    simp [badPrimeExponent, RawCoordinatesSpec.badPrimeExponent]
  let e := badPrimeExponent (coordinateConductor phase) p.val
  let hd : p.val.val ∣ p.val.val ^ e := dvd_pow_self _ hpos
  change ZMod.castHom hd (ZMod p.val.val)
    (LocalUniformity.Compatible.residue p.val.val e (z p.val)) = _
  rw [← OrdinaryV89.ProfiniteInt.residue_at_prime_power,
    OrdinaryV89.ProfiniteInt.residue_compatible _ _ hd]

private theorem radialActive {B : Set Nat.Primes} {a : RadialLogWeights B}
    (phase : PhaseModelData) {p : Nat.Primes} (hp : p ∉ B) (ha : a ⟨p, hp⟩ ≠ 0) :
    ActiveGoodPrime a phase ⟨p, hp⟩ := Or.inl ha

private def moveResidues {B : Set Nat.Primes} {a : RadialLogWeights B}
    {phase : PhaseModelData} (h : ℤ) (x : RawResidueCoordinates a phase) :
    RawResidueCoordinates a phase :=
  (fun p => x.1 p + (h : OrdinaryV89.PrimeIntegers p.val.val),
    fun p => x.2 p + (h : ZMod (p.val.val ^ badPrimeExponent (coordinateConductor phase) p.val)))

private theorem moveResidues_projection {B : Set Nat.Primes} (a : RadialLogWeights B)
    (phase : PhaseModelData) (h : ℤ) (z : ProfiniteInt) :
    moveResidues h (rawResidueProjection a phase z) = rawResidueProjection a phase (translate h z) := by
  apply Prod.ext
  · funext p
    rfl
  · funext p
    change _ = LocalUniformity.Compatible.residue _ _ (z p.val + (h : OrdinaryV89.PrimeIntegers p.val))
    rw [map_add, map_intCast]
    rfl

private theorem moveResidues_measurable {B : Set Nat.Primes} (a : RadialLogWeights B)
    (phase : PhaseModelData) (h : ℤ) :
    Measurable (moveResidues (a := a) (phase := phase) h) := by
  apply Measurable.prodMk
  · exact Measurable.of_eval fun p =>
      ((measurable_pi_apply p).comp measurable_fst).add measurable_const
  · apply Measurable.of_eval
    intro p
    let N := p.val.val ^ badPrimeExponent (coordinateConductor phase) p.val
    let f (x : ZMod N) := x + (h : ZMod N)
    have hm : Measurable (fun x : RawResidueCoordinates a phase => x.2 p) :=
      (measurable_pi_apply p).comp measurable_snd
    exact (measurable_of_countable f).comp hm

private theorem moveResidues_sameBad {B : Set Nat.Primes} {a : RadialLogWeights B}
    {phase : PhaseModelData} (h : ℤ) {x y : RawResidueCoordinates a phase}
    (hm : SameBadPrimeResidues x.2 y.2) :
    SameBadPrimeResidues (moveResidues h x).2 (moveResidues h y).2 := by
  intro p
  have hd : p.val.val ∣ p.val.val ^ badPrimeExponent (coordinateConductor phase) p.val :=
    dvd_pow_self _ (by simp [badPrimeExponent, RawCoordinatesSpec.badPrimeExponent])
  change ZMod.castHom hd (ZMod p.val.val) (x.2 p + (h : ZMod _)) =
    ZMod.castHom hd (ZMod p.val.val) (y.2 p + (h : ZMod _))
  rw [map_add, map_add]
  exact congrArg (· + _) (hm p)

private def rawLive {B : Set Nat.Primes} {q : ℕ+} (x : BadResidueCoordinates B q) : Prop :=
  ∀ p : B, (ZMod.cast (x p) : ZMod p.val.val) ≠ 0

private theorem measurableSet_rawLive {B : Set Nat.Primes} {q : ℕ+} :
    MeasurableSet {x : BadResidueCoordinates B q | rawLive x} := by
  unfold rawLive
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro p
  let f : ZMod (p.val.val ^ badPrimeExponent q p.val) → ZMod p.val.val := ZMod.cast
  have hm : Measurable (fun x : BadResidueCoordinates B q => f (x p)) :=
    (measurable_of_countable f).comp (measurable_pi_apply p)
  exact hm (MeasurableSet.of_discrete (s := {t | t ≠ 0}))

private theorem rawLive_congr {B : Set Nat.Primes} {q : ℕ+} {x y : BadResidueCoordinates B q}
    (hm : SameBadPrimeResidues x y) : rawLive x ↔ rawLive y :=
  forall_congr' fun p => by rw [hm p]

private theorem rawLive_projection {B : Set Nat.Primes} {a : RadialLogWeights B}
    {phase : PhaseModelData} (z : ProfiniteInt) :
    rawLive (rawResidueProjection a phase z).2 ↔ z ∈ RadialSpec.radialLiveSet B :=
  forall_congr' fun p => by rw [badProjection_reduce]

open Classical in
private def liftGood {B : Set Nat.Primes} {a : RadialLogWeights B} {phase : PhaseModelData}
    (x : RawResidueCoordinates a phase) (p : Nat.Primes) : OrdinaryV89.PrimeIntegers p :=
  if hp : p ∉ B then
    if ha : ActiveGoodPrime a phase ⟨p, hp⟩ then x.1 ⟨⟨p, hp⟩, ha⟩ else 1
  else 1

private theorem liftGood_measurable {B : Set Nat.Primes} (a : RadialLogWeights B)
    (phase : PhaseModelData) : Measurable (liftGood (a := a) (phase := phase)) := by
  apply Measurable.of_eval
  intro p
  by_cases hp : p ∉ B
  · by_cases ha : ActiveGoodPrime a phase ⟨p, hp⟩
    · have hm : Measurable (fun x : RawResidueCoordinates a phase => x.1 ⟨⟨p, hp⟩, ha⟩) :=
        (measurable_pi_apply _).comp measurable_fst
      simpa only [liftGood, dite_eq_left hp, dite_eq_left ha] using hm
    · simpa only [liftGood, dite_eq_left hp, dite_eq_right ha] using measurable_const
  · simpa only [liftGood, dite_eq_right hp] using measurable_const

private theorem cutoffUnmasked_congr {B : Set Nat.Primes} {a : RadialLogWeights B} (N : ℕ)
    {x y : ProfiniteInt} (hgood : ∀ (p : Nat.Primes) (hp : p ∉ B), a ⟨p, hp⟩ ≠ 0 → x p = y p) :
    RadialSeriesSpec.cutoffUnmaskedRadius B a N x =
      RadialSeriesSpec.cutoffUnmaskedRadius B a N y := by
  unfold RadialSeriesSpec.cutoffUnmaskedRadius ResidueSpec.centredPrimeSum
  congr 2
  all_goals
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : p ∉ B
    · by_cases ha : a ⟨p, hp⟩ = 0
      · simp [RadialSpec.smallRadialWeight, RadialSpec.largeRadialWeight, hp, ha]
      · simp only [ResidueSpec.valuation, hgood p hp ha]
    · simp [RadialSpec.smallRadialWeight, RadialSpec.largeRadialWeight, hp]

private theorem limUnder_congr_atTop {Y : Type*} [TopologicalSpace Y] [Nonempty Y] (f g : ℕ → Y)
    (h : f =ᶠ[atTop] g) : limUnder atTop f = limUnder atTop g := by
  unfold limUnder
  rw [Filter.map_congr h]

-- The radius uses cutoff functions before taking a measurable version of their limit.
private theorem radius_factor {B : Set Nat.Primes} (a : RadialLogWeights B) (ℓ : ℝ)
    (phase : PhaseModelData) (ha : RadialSpec.AdmissibleRadial B a) :
    ∃ R : RawResidueCoordinates a phase → Path ℝ,
      Measurable R ∧
      (∀ x y, x.1 = y.1 → SameBadPrimeResidues x.2 y.2 → R x = R y) ∧
      ∀ᵐ z ∂ResidueSpec.residueHaar, ∀ h,
        R (rawResidueProjection a phase z) h = ComplexAsMaskSpec.radialAmplitude B a ℓ (translate h z) := by
  classical
  have hlim (h : ℤ) := (coordinate_convergence ha h).exists_seq_tendsto_ae
  choose n hn ht using hlim
  let f (h : ℤ) (i : ℕ) (x : RawResidueCoordinates a phase) :=
    RadialSeriesSpec.cutoffUnmaskedRadius B a (n h i) (liftGood (moveResidues h x))
  let R (x : RawResidueCoordinates a phase) (h : ℤ) :=
    if rawLive (moveResidues h x).2 then Real.exp ℓ * limUnder atTop (fun i => f h i x)
    else 0
  have hf (h i) : Measurable (f h i) :=
    (measurable_cutoffUnmaskedRadius B a _).comp
      ((liftGood_measurable a phase).comp (moveResidues_measurable a phase h))
  refine ⟨R, Measurable.of_eval (fun h => ?_), ?_, ?_⟩
  · let g (x : RawResidueCoordinates a phase) := limUnder atTop (fun i => f h i x)
    have hg : Measurable g :=
      (StronglyMeasurable.limUnder (fun i => (hf h i).stronglyMeasurable)).measurable
    have hm : Measurable (fun x => Real.exp ℓ * g x) := measurable_const.mul hg
    exact hm.ite (measurableSet_rawLive.preimage ((moveResidues_measurable a phase h).snd))
      measurable_const
  · intro x y hgood hbad
    funext h
    have he (i) : f h i x = f h i y := by
      apply cutoffUnmasked_congr
      intro p hp hw
      simp only [liftGood, dite_eq_left hp, dite_eq_left (radialActive phase hp hw),
        moveResidues, hgood]
    have hsame := rawLive_congr (moveResidues_sameBad h hbad)
    exact if_congr hsame (congrArg (Real.exp ℓ * ·) (congrArg (limUnder atTop) (funext he))) rfl
  · filter_upwards [ae_all_iff.2 ht] with z hz h
    have hEq (i) : f h i (rawResidueProjection a phase z) =
        RadialSeriesSpec.cutoffUnmaskedRadius B a (n h i) (translate h z) := by
      apply cutoffUnmasked_congr
      rw [moveResidues_projection]
      intro p hp hw
      simp only [liftGood, dite_eq_left hp, dite_eq_left (radialActive phase hp hw),
        rawResidueProjection, RawCoordinatesSpec.rawResidueProjection]
    have hv := (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp (hz h)
    have he : Tendsto (fun i => f h i (rawResidueProjection a phase z)) atTop
        (𝓝 (RadialSpec.unmaskedRadius B a (translate h z))) :=
      hv.congr' (Eventually.of_forall fun i => (hEq i).symm)
    have hLive : rawLive (moveResidues h (rawResidueProjection a phase z)).2 ↔
        translate h z ∈ RadialSpec.radialLiveSet B := by
      rw [moveResidues_projection, rawLive_projection]
    by_cases hh : translate h z ∈ RadialSpec.radialLiveSet B
    · simp [R, hLive.2 hh, he.limUnder_eq, ComplexAsMaskSpec.radialAmplitude,
        RadialSpec.radialRadius, RadialSpec.radialMask, hh]
    · simp [R, mt hLive.1 hh, ComplexAsMaskSpec.radialAmplitude,
        RadialSpec.radialRadius, RadialSpec.radialMask, hh]

open private phaseApprox phaseApprox_measurable finitePhaseRatio conductorPrimes
  eventually_cutoff from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LocalRatio

private def badProjection (B : Set Nat.Primes) (q : ℕ+) (z : ProfiniteInt) :
    BadResidueCoordinates B q :=
  fun p => LocalUniformity.Compatible.residue _ (badPrimeExponent q p.val) (z p.val)

private theorem badProjection_reduce' {B : Set Nat.Primes} {q : ℕ+} (z : ProfiniteInt) (p : B) :
    (ZMod.cast (badProjection B q z p) : ZMod p.val.val) = ResidueSpec.residue p.val.val z := by
  let e := badPrimeExponent q p.val
  have he : e ≠ 0 := by simp [e, RawCoordinatesSpec.badPrimeExponent]
  let hd : p.val.val ∣ p.val.val ^ e := dvd_pow_self _ he
  change ZMod.castHom hd (ZMod p.val.val) (LocalUniformity.Compatible.residue _ e (z p.val)) = _
  rw [← OrdinaryV89.ProfiniteInt.residue_at_prime_power,
    OrdinaryV89.ProfiniteInt.residue_compatible _ _ hd]

open Classical in
private def liftPhase {B : Set Nat.Primes} {a : RadialLogWeights B} {phase : PhaseModelData}
    (x : RawResidueCoordinates a phase) (p : Nat.Primes) : OrdinaryV89.PrimeIntegers p :=
  if hp : p ∈ B then
    ((x.2 ⟨p, hp⟩).val + p.val ^ badPrimeExponent (coordinateConductor phase) p : ℕ)
  else if liftGood x p = 0 then 1 else liftGood x p

private theorem liftPhase_ne_zero {B : Set Nat.Primes} {a : RadialLogWeights B}
    {phase : PhaseModelData} (x : RawResidueCoordinates a phase) (p : Nat.Primes) :
    liftPhase x p ≠ 0 := by
  classical
  by_cases hp : p ∈ B
  · rw [liftPhase, dite_eq_left hp, Nat.cast_ne_zero]
    exact Nat.ne_of_gt (Nat.add_pos_right _ (Nat.pow_pos p.prop.pos))
  · rw [liftPhase, dite_eq_right hp]
    split_ifs with h
    · exact one_ne_zero
    · exact h

private theorem liftPhase_measurable {B : Set Nat.Primes} (a : RadialLogWeights B)
    (phase : PhaseModelData) : Measurable (liftPhase (a := a) (phase := phase)) := by
  classical
  apply Measurable.of_eval
  intro p
  by_cases hp : p ∈ B
  · let N := p.val ^ badPrimeExponent (coordinateConductor phase) p
    let f (t : ZMod N) : OrdinaryV89.PrimeIntegers p := (t.val + N : ℕ)
    have hm := (measurable_of_countable f).comp
      ((measurable_pi_apply (⟨p, hp⟩ : B)).comp
        (measurable_snd : Measurable (Prod.snd : RawResidueCoordinates a phase → _)))
    simpa only [liftPhase, dite_eq_left hp, f, N] using (show Measurable (fun x : RawResidueCoordinates a phase => f (x.2 ⟨p, hp⟩)) from hm)
  · have hg : Measurable (fun x : RawResidueCoordinates a phase => liftGood x p) :=
      (measurable_pi_apply p).comp (liftGood_measurable a phase)
    have hs : MeasurableSet {x : RawResidueCoordinates a phase | liftGood x p = 0} :=
      measurableSet_eq_fun hg measurable_const
    simp only [liftPhase, dite_eq_right hp]
    exact (measurable_const (a := (1 : OrdinaryV89.PrimeIntegers p))).ite hs hg

private theorem liftPhase_badProjection {B : Set Nat.Primes} {a : RadialLogWeights B}
    {phase : PhaseModelData} (x : RawResidueCoordinates a phase) :
    badProjection B (coordinateConductor phase) (liftPhase x) = x.2 := by
  funext p
  let e := badPrimeExponent (coordinateConductor phase) p.val
  let N := p.val.val ^ e
  letI : NeZero N := ⟨pow_ne_zero _ p.val.prop.ne_zero⟩
  change LocalUniformity.Compatible.residue _ e (liftPhase x p.val) = _
  rw [liftPhase, dite_eq_left p.prop, map_natCast, Nat.cast_add]
  change ((x.2 p).val : ZMod N) + (N : ZMod N) = x.2 p
  rw [ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero]

open Classical in
private theorem liftPhase_good {B : Set Nat.Primes} {a : RadialLogWeights B}
    {phase : PhaseModelData} (x : RawResidueCoordinates a phase) {p : Nat.Primes}
    (hp : p ∉ B) (hA : ActiveGoodPrime a phase ⟨p, hp⟩) :
    liftPhase x p = if x.1 ⟨⟨p, hp⟩, hA⟩ = 0 then 1 else x.1 ⟨⟨p, hp⟩, hA⟩ := by
  simp only [liftPhase, dite_eq_right hp, liftGood, dite_eq_left hp, dite_eq_left hA]

private def castBad {B : Set Nat.Primes} {q q' : ℕ+} (e : q = q')
    (x : BadResidueCoordinates B q) : BadResidueCoordinates B q' := e ▸ x

private theorem selfComparison_projection {B : Set Nat.Primes} (k : ℕ) (χ : ModelCharacter)
    (z : ProfiniteInt) :
    let L := comparisonModulus B k χ χ
    letI : NeZero (L : ℕ) := ⟨L.ne_zero⟩
    selfComparisonResidue k χ (badProjection B χ.level z) = ResidueSpec.residue (L : ℕ) z := by
  intro L
  let q := liveModulus B k χ.level
  letI : NeZero (q : ℕ) := ⟨q.ne_zero⟩
  have h := liveCoordinateResidueProjection B (fun _ => 0) (.fixed 1 χ 1 0 1) k z
  have hv : liveCoordinateResidue k (badProjection B χ.level z) = ResidueSpec.residue (q : ℕ) z := h
  change (ZMod.ringEquivCongr (selfModulusEq B k χ))
    (liveCoordinateResidue k (badProjection B χ.level z)) = _
  rw [hv]
  have hd : (L : ℕ) ∣ (q : ℕ) := by
    rw [show (L : ℕ) = (q : ℕ) from (selfModulusEq B k χ).symm]
  have hm : (ZMod.ringEquivCongr (selfModulusEq B k χ)).toRingHom =
      ZMod.castHom hd (ZMod (L : ℕ)) := RingHom.ext_zmod _ _
  change (ZMod.ringEquivCongr (selfModulusEq B k χ)).toRingHom (ResidueSpec.residue (q : ℕ) z) = _
  rw [hm, OrdinaryV89.ProfiniteInt.residue_compatible _ _ hd]

private theorem rawLive_liftPhase {B : Set Nat.Primes} {a : RadialLogWeights B}
    {phase : PhaseModelData} (x : RawResidueCoordinates a phase) :
    rawLive x.2 ↔ liftPhase x ∈ RadialSpec.radialLiveSet B := by
  have he (p : B) : (ZMod.cast (x.2 p) : ZMod p.val.val) =
      ResidueSpec.residue p.val.val (liftPhase x) := by
    rw [← badProjection_reduce' (q := coordinateConductor phase) (liftPhase x) p,
      liftPhase_badProjection]
  exact forall_congr' fun p => by rw [he p]

private theorem castBad_projection {B : Set Nat.Primes} {q q' : ℕ+} (e : q = q')
    (z : ProfiniteInt) : castBad e (badProjection B q z) = badProjection B q' z := by
  subst q'
  rfl

private theorem castBad_addInt {B : Set Nat.Primes} {q q' : ℕ+} (e : q = q')
    (b : BadResidueCoordinates B q) (h : ℤ) :
    castBad e (fun p : B => b p + (h : ZMod (p.val.val ^ badPrimeExponent q p.val))) =
      castBad e b + (fun p : B => (h : ZMod (p.val.val ^ badPrimeExponent q' p.val))) := by
  subst q'
  rfl

private theorem comparisonResidue_castInt {B : Set Nat.Primes} (k : ℕ) (χ : ModelCharacter)
    (h : ℤ) :
    selfComparisonResidue k χ
      (fun p : B => (h : ZMod (p.val.val ^ badPrimeExponent χ.level p.val))) =
      (h : ZMod (comparisonModulus B k χ χ : ℕ)) := by
  let L := comparisonModulus B k χ χ
  letI : NeZero (L : ℕ) := ⟨L.ne_zero⟩
  have hh : (fun p : B => (h : ZMod (p.val.val ^ badPrimeExponent χ.level p.val))) =
      badProjection B χ.level (ResidueSpec.diagonal h) := by
    funext p
    change (h : ZMod _) = LocalUniformity.Compatible.residue _ _ (h : OrdinaryV89.PrimeIntegers p.val)
    rw [map_intCast]
  rw [hh, selfComparison_projection]
  exact map_intCast _ h

private theorem comparisonResidue_move {B : Set Nat.Primes} {a : RadialLogWeights B}
    {phase : PhaseModelData} (h : ℤ) (x : RawResidueCoordinates a phase)
    {χ : ModelCharacter} (e : coordinateConductor phase = χ.level) (k : ℕ) :
    let L := comparisonModulus B k χ χ
    letI : NeZero (L : ℕ) := ⟨L.ne_zero⟩
    ResidueSpec.residue (L : ℕ) (liftPhase (moveResidues h x)) =
      selfComparisonResidue k χ (castBad e x.2) + (h : ZMod (L : ℕ)) := by
  intro L
  let u := moveResidues h x
  have H : badProjection B χ.level (liftPhase u) =
      castBad e (fun p => x.2 p + (h : ZMod (p.val.val ^
        badPrimeExponent (coordinateConductor phase) p.val))) :=
    (castBad_projection e (liftPhase u)).symm.trans
      (congrArg (castBad e) (liftPhase_badProjection u))
  calc
    ResidueSpec.residue (L : ℕ) (liftPhase u) =
        selfComparisonResidue k χ (badProjection B χ.level (liftPhase u)) :=
      (selfComparison_projection (B := B) k χ (liftPhase u)).symm
    _ = selfComparisonResidue k χ (castBad e x.2) +
        selfComparisonResidue k χ (fun p : B => (h : ZMod (p.val.val ^ badPrimeExponent χ.level p.val))) :=
      (congrArg (selfComparisonResidue k χ) H).trans
        ((congrArg (selfComparisonResidue k χ) (castBad_addInt e x.2 h)).trans
          (comparisonResidue_add _ _))
    _ = _ := congrArg (selfComparisonResidue k χ (castBad e x.2) + ·)
      (comparisonResidue_castInt k χ h)

private theorem finitePhaseRatio_self (B : Set Nat.Primes) (k : ℕ) (χ : ModelCharacter)
    (w : Phase) {y y' : ProfiniteInt}
    (hm : ∀ p : B, ResidueSpec.residue p.val.val y = ResidueSpec.residue p.val.val y')
    (hg : ∀ p, PhaseActive B χ w p → y p = y' p)
    (hLive : y ∈ RadialSpec.radialLiveSet B) (hy : ∀ p, y p ≠ 0) (hy' : ∀ p, y' p ≠ 0)
    (N : ℕ) (hN : conductorPrimes (χ.level.lcm χ.level) ∪
      liveModulusPrimes B k (χ.level.lcm χ.level) ⊆ primesThrough N) :
    let L := comparisonModulus B k χ χ
    letI : NeZero (L : ℕ) := ⟨L.ne_zero⟩
    phaseApprox χ w N y / phaseApprox χ w N y' = comparisonRatio B k χ χ w w
      (ResidueSpec.residue (L : ℕ) y' - ResidueSpec.residue (L : ℕ) y)
      (ResidueSpec.residue (L : ℕ) y) := by
  intro L
  have ha : LocalRatioSpec.AdmissibleDisplacement B χ w (y' - y) := by
    refine ⟨fun p => ?_, fun p hp => ?_⟩
    · rw [map_sub, hm p, sub_self]
    · change y' p - y p = 0
      rw [hg p hp, sub_self]
  have he : y + (y' - y) = y' := by abel
  have h := finitePhaseRatio B k (χ₁ := χ) (χ₂ := χ) (w₁ := w) (w₂ := w)
    (fun _ _ => rfl) ha hLive hy (by simpa only [he] using hy') N hN
  simpa only [he, map_sub, LocalRatioSpec.badCentreTerm, sub_self, zero_div,
    Finset.sum_const_zero, neg_zero, Circle.exp_zero, one_mul] using h

private theorem liftPhase_projection_residue {B : Set Nat.Primes} (a : RadialLogWeights B)
    (phase : PhaseModelData) (χ : ModelCharacter) (e : coordinateConductor phase = χ.level)
    (k : ℕ) (y : ProfiniteInt) :
    let L := comparisonModulus B k χ χ
    letI : NeZero (L : ℕ) := ⟨L.ne_zero⟩
    ResidueSpec.residue (L : ℕ) (liftPhase (rawResidueProjection a phase y)) =
      ResidueSpec.residue (L : ℕ) y := by
  intro L
  rw [← selfComparison_projection k χ (liftPhase _), ← selfComparison_projection k χ y]
  have hc (q : ℕ+) (e' : coordinateConductor phase = q) :
      badProjection B q (liftPhase (rawResidueProjection a phase y)) = badProjection B q y := by
    subst q
    exact liftPhase_badProjection _
  rw [hc χ.level e]

private theorem comparisonRatio_self_zero (B : Set Nat.Primes) (k : ℕ)
    (χ : ModelCharacter) (w : Phase) (x : ZMod (comparisonModulus B k χ χ : ℕ)) :
    comparisonRatio B k χ χ w w 0 x = 1 := by
  change CosetTestSpec.comparisonRatio B k χ χ w w 0 x = 1
  unfold CosetTestSpec.comparisonRatio
  rw [show CosetTestSpec.comparisonCentre B χ χ w w = 1 from comparisonCentre_self B χ w]
  simp

private theorem castBad_same {B : Set Nat.Primes} {q q' : ℕ+} (e : q = q')
    (x y : BadResidueCoordinates B q) :
    SameBadPrimeResidues (castBad e x) (castBad e y) ↔ SameBadPrimeResidues x y := by
  subst q'
  rfl

-- On live sites the ratio already agrees at every sufficiently large cutoff.
open Classical in
private theorem signal_factor {B : Set Nat.Primes} (a : RadialLogWeights B)
    (phase : PhaseModelData) (χ : ModelCharacter) (w : Phase) (k : ℕ)
    (e : coordinateConductor phase = χ.level) (hw : ResidueSpec.AdmissiblePhase w)
    (hactive : ∀ p : Nat.Primes, ∀ hp : PhaseActive B χ w p,
      ActiveGoodPrime a phase ⟨p, hp.1⟩) :
    let X := RawResidueCoordinates a phase × (Fin (k + 1) → Circle)
    ∃ S : X → Path (Circle ⊕ Unit),
      Measurable S ∧
      (∀ x y, x.1.1 = y.1.1 →
        phaseCoordinatesRelated k χ w (castBad e x.1.2) (castBad e y.1.2)
          (binomialPhase x.2) (binomialPhase y.2) → S x = S y) ∧
      ∀ᵐ z ∂ResidueSpec.residueHaar, ∀ A h,
        S (rawResidueProjection a phase z, A) h =
          if translate h z ∈ RadialSpec.radialLiveSet B then
            Sum.inl (ResidueSpec.localFactorPath χ w z h * binomialPhase A h)
          else Sum.inr () := by
  classical
  intro X
  let L := comparisonModulus B k χ χ
  letI : NeZero (L : ℕ) := ⟨L.ne_zero⟩
  let F (h : ℤ) (x : X) := liftPhase (moveResidues h x.1)
  have hlim (h : ℤ) : TendstoInMeasure ResidueSpec.residueHaar
      (fun N z => phaseApprox χ w N (translate h z)) atTop (fun z => localFactorPath χ w z h) :=
    (LocalSeries.localFactorVersions χ w hw).2 h
  choose n hn ht using fun h => (hlim h).exists_seq_tendsto_ae
  let f (h : ℤ) (i : ℕ) (x : X) := phaseApprox χ w (n h i) (F h x) * binomialPhase x.2 h
  let S (x : X) (h : ℤ) : Circle ⊕ Unit :=
    if rawLive (moveResidues h x.1).2 then Sum.inl (limUnder atTop (fun i => f h i x))
    else Sum.inr ()
  have hf (h i) : Measurable (f h i) := by
    have hF : Measurable (F h) := (liftPhase_measurable a phase).comp
      ((moveResidues_measurable a phase h).comp measurable_fst)
    exact ((phaseApprox_measurable χ w (n h i)).comp hF).mul
      ((measurable_pi_apply h).comp ((measurable_binomialPhase k).comp measurable_snd))
  have hN (h : ℤ) : ∀ᶠ i in atTop, conductorPrimes (χ.level.lcm χ.level) ∪
      liveModulusPrimes B k (χ.level.lcm χ.level) ⊆ primesThrough (n h i) :=
    (hn h).tendsto_atTop.eventually (eventually_cutoff _)
  refine ⟨S, Measurable.of_eval (fun h => ?_), ?_, ?_⟩
  · have hg : Measurable (fun x : X => limUnder atTop (fun i => f h i x)) :=
      (StronglyMeasurable.limUnder fun i => (hf h i).stronglyMeasurable).measurable
    exact (measurable_inl.comp hg).ite
      (measurableSet_rawLive.preimage (((moveResidues_measurable a phase h).comp measurable_fst).snd))
      measurable_const
  · intro x y hgood hr
    obtain ⟨hbad', hpoly⟩ := hr
    have hbad := (castBad_same e _ _).1 hbad'
    funext h
    have hlive := rawLive_congr (moveResidues_sameBad h hbad)
    by_cases hx : rawLive (moveResidues h x.1).2
    · have hLive := (rawLive_liftPhase _).1 hx
      have hxR := comparisonResidue_move h x.1 e k
      have hyR := comparisonResidue_move h y.1 e k
      have hU : IsUnit (ResidueSpec.residue (L : ℕ) (F h x)) :=
        liveResidueOfLive B k (χ.level.lcm χ.level) (F h x) hLive
      have hp := hpoly h (hxR ▸ hU)
      have hm (p : B) : ResidueSpec.residue p.val.val (F h x) =
          ResidueSpec.residue p.val.val (F h y) := by
        rw [← badProjection_reduce' (q := coordinateConductor phase) (F h x) p,
          ← badProjection_reduce' (q := coordinateConductor phase) (F h y) p]
        change ZMod.cast (badProjection B _ (liftPhase _) p) =
          (ZMod.cast (badProjection B _ (liftPhase _) p) : ZMod p.val.val)
        rw [liftPhase_badProjection, liftPhase_badProjection]
        exact moveResidues_sameBad h hbad p
      have hg (p : Nat.Primes) (hp : PhaseActive B χ w p) : F h x p = F h y p := by
        change liftPhase _ p = liftPhase _ p
        rw [liftPhase_good _ hp.1 (hactive p hp), liftPhase_good _ hp.1 (hactive p hp)]
        simp only [moveResidues, hgood]
      have hEq : (fun i => f h i x) =ᶠ[atTop] (fun i => f h i y) := by
        filter_upwards [hN h] with i hi
        have hratio := finitePhaseRatio_self B k χ w hm hg hLive
          (liftPhase_ne_zero _) (liftPhase_ne_zero _) _ hi
        change phaseApprox χ w (n h i) (F h x) / phaseApprox χ w (n h i) (F h y) =
          comparisonRatio B k χ χ w w (ResidueSpec.residue (L : ℕ) (F h y) -
            ResidueSpec.residue (L : ℕ) (F h x)) (ResidueSpec.residue (L : ℕ) (F h x)) at hratio
        have he : selfComparisonResidue k χ (castBad e y.1.2) + (h : ZMod (L : ℕ)) -
            (selfComparisonResidue k χ (castBad e x.1.2) + (h : ZMod (L : ℕ))) =
              selfComparisonResidue k χ (castBad e y.1.2) -
                selfComparisonResidue k χ (castBad e x.1.2) := by abel
        change binomialPhase y.2 h / binomialPhase x.2 h =
          comparisonRatio B k χ χ w w
            (selfComparisonResidue k χ (castBad e y.1.2) -
              selfComparisonResidue k χ (castBad e x.1.2))
            (selfComparisonResidue k χ (castBad e x.1.2) + (h : ZMod (L : ℕ))) at hp
        rw [hxR, hyR, he, ← hp, div_eq_div_iff_mul_eq_mul] at hratio
        simpa only [f] using hratio.trans (mul_comm _ _)
      simp only [S, ite_eq_left hx, ite_eq_left (hlive.1 hx), limUnder_congr_atTop _ _ hEq]
    · simp [S, hx, mt hlive.2 hx]
  · filter_upwards [ae_all_iff.2 ht, ResidueBasics.valuationsFinite] with z hz hzfin A h
    let y := translate h z
    let x : X := (rawResidueProjection a phase z, A)
    have hLive : rawLive (moveResidues h x.1).2 ↔ y ∈ RadialSpec.radialLiveSet B := by
      dsimp only [x, y]
      rw [moveResidues_projection, rawLive_projection]
    by_cases hyLive : y ∈ RadialSpec.radialLiveSet B
    · have hy (p : Nat.Primes) : y p ≠ 0 :=
        fun hh => hzfin p h (extendedValuationAtZero p y hh)
      have hFy : F h x = liftPhase (rawResidueProjection a phase y) := by
        unfold F
        rw [show moveResidues h x.1 = rawResidueProjection a phase y from moveResidues_projection a phase h z]
      have hm (p : B) : ResidueSpec.residue p.val.val y = ResidueSpec.residue p.val.val (F h x) := by
        rw [hFy, ← badProjection_reduce' (q := coordinateConductor phase) y p,
          ← badProjection_reduce' (q := coordinateConductor phase) (liftPhase _) p,
          liftPhase_badProjection]
        rfl
      have hg (p : Nat.Primes) (hp : PhaseActive B χ w p) : y p = F h x p := by
        rw [hFy, liftPhase_good _ hp.1 (hactive p hp)]
        change y p = if y p = 0 then 1 else y p
        rw [ite_eq_right (hy p)]
      have hr : ResidueSpec.residue (L : ℕ) (F h x) = ResidueSpec.residue (L : ℕ) y := by
        rw [hFy]
        exact liftPhase_projection_residue a phase χ e k y
      have heq : (fun i => f h i x) =ᶠ[atTop]
          (fun i => phaseApprox χ w (n h i) y * binomialPhase A h) := by
        filter_upwards [hN h] with i hi
        have he := finitePhaseRatio_self B k χ w hm hg hyLive hy (liftPhase_ne_zero _) _ hi
        change phaseApprox χ w (n h i) y / phaseApprox χ w (n h i) (F h x) =
          comparisonRatio B k χ χ w w (ResidueSpec.residue (L : ℕ) (F h x) -
            ResidueSpec.residue (L : ℕ) y) (ResidueSpec.residue (L : ℕ) y) at he
        rw [hr, sub_self, comparisonRatio_self_zero, div_eq_one] at he
        exact congrArg (· * binomialPhase A h) he.symm
      have hl := ((hz h).mul tendsto_const_nhds).congr' heq.symm
      change S x h = _
      rw [show S x h = Sum.inl (limUnder atTop (fun i => f h i x)) from ite_eq_left (hLive.2 hyLive),
        hl.limUnder_eq, ite_eq_left hyLive]
    · change S x h = _
      rw [show S x h = Sum.inr () from ite_eq_right (mt hLive.1 hyLive),
        ite_eq_right (show translate h z ∉ RadialSpec.radialLiveSet B from hyLive)]

open CoordinateClassesSpec (CoordinateObservationFactors liveSignal phaseSiteLaw haarSiteLaw)
open AbstractMaskSpec (ResidueMask MaskNoise maskInnovation maskedSite scaleMasked maskPhase)
open ComplexAsMaskSpec (RepresentsRadialMask)
open ShiftLimits.ProcessSpec (circleHaar)
open ShiftLimits.LiftingSpec (rootSection)
open private sampleKernel sampleKernel_markov measurable_maskedSite measurable_scaleMasked from
  MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.AbstractMask
open private sampleKernel_apply from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.AbstractMask
open private radialAmplitude_pos from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ComplexAsMask

private def siteLawFromSample {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : ProbabilityMeasure Y) (f : X × Y → ℂ) (hf : Measurable f) (x : X) :
    ProbabilityMeasure ℂ :=
  letI : IsMarkovKernel (sampleKernel ν f) := sampleKernel_markov ν hf
  ⟨sampleKernel ν f x, inferInstance⟩

private theorem measurable_siteLawFromSample {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : ProbabilityMeasure Y) (f : X × Y → ℂ) (hf : Measurable f) :
    Measurable (siteLawFromSample ν f hf) :=
  (sampleKernel ν f).measurable.subtype_mk

private def haarRead (p : ℝ × Circle) : ℂ := (p.1 : ℂ) * (p.2 : ℂ)

private theorem measurable_haarRead : Measurable haarRead :=
  (Complex.continuous_ofReal.measurable.comp measurable_fst).mul
    (measurable_subtype_coe.comp measurable_snd)

private def readSignal (s : Circle ⊕ Unit) : Circle := s.elim id (fun _ => 1)

private theorem measurable_readSignal : Measurable readSignal :=
  measurable_id.sumElim measurable_const

private def phaseRead (r : ℕ+) (p : (ℝ × (Circle ⊕ Unit)) × (Circle × Circle)) : ℂ :=
  (p.1.1 : ℂ) * ((rootSection r (readSignal p.1.2 * p.2.1) * p.2.2 : Circle) : ℂ)

private theorem measurable_phaseRead (r : ℕ+) : Measurable (phaseRead r) := by
  have hs : Measurable (fun p : (ℝ × (Circle ⊕ Unit)) × (Circle × Circle) =>
      readSignal p.1.2 * p.2.1) :=
    (measurable_readSignal.comp measurable_fst.snd).mul measurable_snd.fst
  exact (Complex.continuous_ofReal.measurable.comp measurable_fst.fst).mul
    (measurable_subtype_coe.comp
      (((ShiftLimits.LiftingSpec.measurable_rootSection r).comp hs).mul measurable_snd.snd))

private theorem maskRadius_live {B : Set Nat.Primes} {a : RadialLogWeights B} {ℓ : ℝ}
    {M : ResidueMask} {D : ProfiniteInt → Circle} (hM : RepresentsRadialMask M B a ℓ D)
    (z : ProfiniteInt) : 0 < M.radius z ↔ z ∈ RadialSpec.radialLiveSet B := by
  change 0 < (M.radius z : ℝ) ↔ _
  rw [hM.1, radialAmplitude_pos]

private theorem haarSite_as_sample (M : ResidueMask) (z : ProfiniteInt) (h : ℤ) :
    siteLawFromSample circleHaar haarRead measurable_haarRead (M.radius (translate h z) : ℝ) =
      haarSiteLaw M z h := by
  apply ProbabilityMeasure.toMeasure_injective
  change sampleKernel circleHaar haarRead _ =
    sampleKernel circleHaar (fun p => scaleMasked M h p.1 p.2) z
  rw [sampleKernel_apply _ measurable_haarRead, sampleKernel_apply _ (measurable_scaleMasked M h)]
  rfl

private theorem phaseSite_as_sample {B : Set Nat.Primes} {a : RadialLogWeights B} {ℓ : ℝ}
    {χ : ModelCharacter} {w : Phase} (M : ResidueMask) (r : ℕ+) (ρ : MaskNoise)
    (hM : RepresentsRadialMask M B a ℓ (ResidueSpec.localFactor χ w))
    (z : ProfiniteInt) (P : Path Circle) (h : ℤ) :
    siteLawFromSample (maskInnovation r ρ) (phaseRead r) (measurable_phaseRead r)
      ((M.radius (translate h z) : ℝ), liveSignal M χ w z P h) = phaseSiteLaw M r ρ z P h := by
  apply ProbabilityMeasure.toMeasure_injective
  change sampleKernel (maskInnovation r ρ) (phaseRead r) _ =
    sampleKernel (maskInnovation r ρ) (fun p => maskedSite M r h p.1 p.2.1 p.2.2) (z, P)
  rw [sampleKernel_apply _ (measurable_phaseRead r),
    sampleKernel_apply _ (measurable_maskedSite M r h)]
  congr 1
  funext v
  by_cases hz : 0 < M.radius (translate h z)
  · have hD : maskPhase M (translate h z) = ResidueSpec.localFactor χ w (translate h z) := by
      change AbstractMaskSpec.maskPhase M (translate h z) = _
      unfold AbstractMaskSpec.maskPhase
      rw [dite_eq_left hz]
      exact hM.2 _ hz
    simp only [phaseRead, liveSignal, ite_eq_left hz, readSignal, Sum.elim_inl, id_eq,
      AbstractMaskSpec.maskedSite, AbstractMaskSpec.scaleMasked, hD, ResidueSpec.localFactorPath]
  · have hzero : M.radius (translate h z) = 0 := le_antisymm (not_lt.mp hz) zero_le
    simp only [phaseRead, AbstractMaskSpec.maskedSite, AbstractMaskSpec.scaleMasked, hzero, NNReal.coe_zero, Complex.ofReal_zero,
      zero_mul]

private theorem phase_observation {B : Set Nat.Primes} (a : RadialLogWeights B)
    (ℓ : ℝ) (phase : PhaseModelData) (k : ℕ)
    (r : ℕ+) (χ : ModelCharacter) (w : Phase) (ρ : MaskNoise)
    (e : coordinateConductor phase = χ.level) (M : ResidueMask)
    (hM : RepresentsRadialMask M B a ℓ (ResidueSpec.localFactor χ w))
    (ha : RadialSpec.AdmissibleRadial B a) (hw : ResidueSpec.AdmissiblePhase w)
    (hactive : ∀ p : Nat.Primes, ∀ hp : PhaseActive B χ w p,
      ActiveGoodPrime a phase ⟨p, hp.1⟩) :
    let X := RawResidueCoordinates a phase × (Fin (k + 1) → Circle)
    ∃ F : X → Path (ℝ × (Circle ⊕ Unit) × ProbabilityMeasure ℂ), Measurable F ∧
      (∀ x y, x.1.1 = y.1.1 →
        phaseCoordinatesRelated k χ w (castBad e x.1.2) (castBad e y.1.2)
          (binomialPhase x.2) (binomialPhase y.2) → F x = F y) ∧
      ∀ᵐ z ∂ResidueSpec.residueHaar, ∀ A h, F (rawResidueProjection a phase z, A) h =
        ((M.radius (translate h z) : ℝ), liveSignal M χ w z (binomialPhase A) h,
          phaseSiteLaw M r ρ z (binomialPhase A) h) := by
  classical
  intro X
  obtain ⟨S, hS, hSinv, hSae⟩ := signal_factor a phase χ w k e hw hactive
  obtain ⟨R, hR, hRinv, hRae⟩ := radius_factor a ℓ phase ha
  let K := siteLawFromSample (maskInnovation r ρ) (phaseRead r) (measurable_phaseRead r)
  let F (x : X) (h : ℤ) := (R x.1 h, S x h, K (R x.1 h, S x h))
  refine ⟨F, Measurable.of_eval (fun h => ?_), ?_, ?_⟩
  · have hRm : Measurable (fun x : X => R x.1 h) :=
      (measurable_pi_apply h).comp (hR.comp measurable_fst)
    have hSm : Measurable (fun x : X => S x h) := (measurable_pi_apply h).comp hS
    exact hRm.prodMk (hSm.prodMk ((measurable_siteLawFromSample _ _ _).comp (hRm.prodMk hSm)))
  · intro x y hgood hrel
    have heR := hRinv x.1 y.1 hgood ((castBad_same e _ _).1 hrel.1)
    have heS := hSinv x y hgood hrel
    funext h
    simp only [F, heR, congrFun heS h]
  · filter_upwards [hRae, hSae] with z hzR hzS A h
    have hr := (hzR h).trans (hM.1 _).symm
    have hs : S (rawResidueProjection a phase z, A) h =
        liveSignal M χ w z (binomialPhase A) h := by
      rw [hzS A h, liveSignal]
      exact if_congr (maskRadius_live hM _).symm rfl rfl
    change (R (rawResidueProjection a phase z) h, S (rawResidueProjection a phase z, A) h,
      K (_, _)) = _
    rw [hr, hs]
    exact congrArg (fun m => (_, _, m)) (phaseSite_as_sample M r ρ hM z _ h)

theorem coordinateObservation : coordinateObservationStatement := by
  intro B a ℓ phase ha
  cases phase with
  | haar =>
      intro M hM
      obtain ⟨R, hR, _, hRae⟩ := radius_factor a ℓ .haar ha
      let K := siteLawFromSample circleHaar haarRead measurable_haarRead
      let F (C : RawCoordinates a .haar) (h : ℤ) : ℝ × (Circle ⊕ Unit) × ProbabilityMeasure ℂ :=
        (R C.1 h, Sum.inr (), K (R C.1 h))
      refine ⟨F, Measurable.of_eval (fun h => ?_), fun _ _ h => congrArg F h, ?_⟩
      · have hRm : Measurable (fun C : RawCoordinates a .haar => R C.1 h) :=
          (measurable_pi_apply h).comp (hR.comp measurable_fst)
        exact hRm.prodMk (measurable_const.prodMk ((measurable_siteLawFromSample _ _ _).comp hRm))
      · filter_upwards [hRae] with z hz A h
        have hr := (hz h).trans (hM.1 _).symm
        change (R (rawResidueProjection a .haar z) h, Sum.inr (),
          K (R (rawResidueProjection a .haar z) h)) = _
        rw [hr]
        exact congrArg (fun m => (_, _, m)) (haarSite_as_sample M z h)
  | fixed r χ w t η =>
      intro hw _ M ρ hM _
      obtain ⟨F, hf, hi, hae⟩ := phase_observation a ℓ (.fixed r χ w t η) 0 r χ w ρ
        rfl M hM ha hw (fun p hp => Or.inr hp.2)
      exact ⟨F, hf, fun x y h => hi x y h.1 h.2, hae⟩
  | moving r χ w d β ρ =>
      intro hw _ M σ hM _
      obtain ⟨F, hf, hi, hae⟩ := phase_observation a ℓ (.moving r χ w d β ρ)
        (coordinateDegree (.moving r χ w d β ρ)) r χ w σ rfl M hM ha hw
        (fun p hp => Or.inr hp.2)
      exact ⟨F, hf, fun x y h => hi x y h.1 h.2, hae⟩

end
end ComplexShiftLimits.CoordinateClasses

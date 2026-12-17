import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.FixedEigenvalues
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LeadingErgodic
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PinskerCoordinates
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FixedZeroCoordinates
import Mathlib.MeasureTheory.Function.FactorsThrough
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.SpectralData
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CoordinateClasses
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ConditionOnKernel
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MaskStationary
import Mathlib.Probability.Kernel.MeasurableIntegral
import Batteries.Tactic.OpenPrivate

open MeasureTheory
open scoped BigOperators

namespace ComplexShiftLimits.FixedEigenvalues

open FixedEigenvaluesSpec
open ShiftSpec (Path Phase)
open ResidueSpec RawCoordinatesSpec PhaseModelSpec CosetTestSpec TopCoordinatesSpec
open CandidateBoundsSpec

noncomputable section

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open private selfTestPairs from MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.SpectralData
open private circleUnitValue from MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.LocalPairs
open private candidate_constant_on_one from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CandidateBounds

private theorem residuePrimeCharacter_isOfFinOrder (χ : ModelCharacter) (p : Nat.Primes)
    {L : ℕ+} (x : ZMod (L : ℕ)) :
    IsOfFinOrder (residuePrimeCharacter χ p x) := by
  classical
  unfold residuePrimeCharacter CosetTestSpec.residuePrimeCharacter
  split
  next hp =>
    dsimp only
    by_cases hu : IsUnit (ZMod.cast x : ZMod (p.val ^ (χ.level : ℕ).factorization p.val))
    · rw [dite_eq_left hu]
      let m := p.val ^ (χ.level : ℕ).factorization p.val
      let : NeZero m := ⟨pow_ne_zero _ p.prop.ne_zero⟩
      let ψ := LocalPairsSpec.conductorPrimeCharacter χ ⟨p.val, hp⟩
      have hx : circleUnitValue ψ hu.unit =
          ⟨ψ (ZMod.cast x), (mem_sphere_zero_iff_norm).2 (by
            rw [← hu.unit_spec]; exact ψ.unit_norm_eq_one hu.unit)⟩ :=
        Subtype.ext (congrArg ψ hu.unit_spec)
      exact hx ▸ (circleUnitValue ψ).isOfFinOrder (isOfFinOrder_of_finite hu.unit)
    · rw [dite_eq_right hu]
      exact IsOfFinOrder.one
  next => exact IsOfFinOrder.one

private theorem comparisonRatio_self_isOfFinOrder (B : Set Nat.Primes) (k : ℕ)
    (χ : ModelCharacter) (w : Phase)
    (a x : ZMod (comparisonModulus B k χ χ : ℕ)) :
    IsOfFinOrder (comparisonRatio B k χ χ w w a x) := by
  classical
  have hc : comparisonCentre B χ χ w w = 1 := by
    simp [comparisonCentre, CosetTestSpec.comparisonCentre]
  unfold comparisonRatio CosetTestSpec.comparisonRatio
  rw [show CosetTestSpec.comparisonCentre B χ χ w w = 1 from hc, one_mul]
  apply Finset.prod_induction _ IsOfFinOrder (fun _ _ => IsOfFinOrder.mul) IsOfFinOrder.one
  intro p _
  exact (residuePrimeCharacter_isOfFinOrder χ p x).mul
    (residuePrimeCharacter_isOfFinOrder χ p (x + a)).inv

private theorem candidatePenultimate_isOfFinOrder {B : Set Nat.Primes}
    {k : ℕ+} {χ : ModelCharacter} {w : Phase}
    {c : ZMod (comparisonModulus B k χ χ : ℕ) × Path Circle}
    (hc : c ∈ comparisonCandidates B k χ χ w w)
    (ht : iteratedPhaseDifference k c.2 = 1) :
    IsOfFinOrder (leadingDifference ((k : ℕ) - 1) c.2) := by
  have hk : (k : ℕ) - 1 + 1 = k := Nat.sub_add_cancel k.pos
  have hQ : IsPhasePolynomial ((k : ℕ) - 1) c.2 := by
    unfold IsPhasePolynomial TopCoordinatesSpec.IsPhasePolynomial
    rwa [hk]
  by_cases hj : (k : ℕ) - 1 = 0
  · rw [hj] at hQ ⊢
    obtain ⟨A, hA, _⟩ := (ComplexShiftLimits.phasePolynomialExpansion 0 _).1 hQ
    have hconst (n : ℤ) : c.2 n = A 0 := by
      rw [hA]
      simp [binomialPhase]
    have hunit : IsUnit ((1 : ℤ) : ZMod (comparisonModulus B k χ χ : ℕ)) := by
      simpa only [Int.cast_one] using isUnit_one
    have he : leadingDifference 0 c.2 =
        comparisonRatio B k χ χ w w c.1 1 := by
      calc
        leadingDifference 0 c.2 = c.2 0 := rfl
        _ = c.2 1 := (hconst 0).trans (hconst 1).symm
        _ = _ := by simpa only [Int.cast_one] using hc.2.2 1 hunit
    rw [he]
    exact comparisonRatio_self_isOfFinOrder B k χ w _ _
  · let L := comparisonModulus B k χ χ
    refine isOfFinOrder_iff_pow_eq_one.mpr
      ⟨(L : ℕ) ^ ((k : ℕ) - 1), pow_pos L.pos _, ?_⟩
    exact (ComplexShiftLimits.coefficientBound L _ _ hQ (candidate_constant_on_one hc)).2
      (Nat.pos_of_ne_zero hj)

private theorem selfPairsFinite {B : Set Nat.Primes} (a : RadialLogWeights B)
    (phase : PhaseModelData) (k : ℕ+) (χ : ModelCharacter) (w : Phase)
    (hq : coordinateConductor phase = χ.level) :
    (selfTestPairs a phase k χ w hq).Finite ∧
    ∀ q ∈ selfTestPairs a phase k χ w hq, IsOfFinOrder q.2 := by
  dsimp only [selfTestPairs]
  refine ⟨((ComplexShiftLimits.comparisonCandidatesFinite B k χ χ w w).subset
    (fun _ h => h.1)).image _, ?_⟩
  rintro _ ⟨c, hc, rfl⟩
  exact candidatePenultimate_isOfFinOrder hc.1 hc.2

theorem spectralPairsFinite : spectralPairsFiniteStatement := by
  intro B a phase k
  cases phase with
  | haar => simp [SpectralDataSpec.spectralPairs]
  | fixed r χ w t η => exact selfPairsFinite a (.fixed r χ w t η) k χ w rfl
  | moving r χ w d β ρ => exact selfPairsFinite a (.moving r χ w d β ρ) k χ w rfl

theorem infiniteOrderMultiplier : infiniteOrderMultiplierStatement := by
  classical
  intro B a phase k t ht
  obtain ⟨hfin, horder⟩ := spectralPairsFinite B a phase k
  let s := hfin.toFinset
  let n := ∏ q ∈ s, orderOf (q.2 : Circle)
  have hn : 0 < n := Finset.prod_pos fun q hq => (horder q (hfin.mem_toFinset.mp hq)).orderOf_pos
  let ω : ResidueCharacter a phase := ⟨1, continuous_const⟩
  refine ⟨n, ω, by exact_mod_cast hn, ?_, ?_⟩
  · intro q hq
    have hd : orderOf q.2 ∣ n := Finset.dvd_prod_of_mem _ (hfin.mem_toFinset.mpr hq)
    have he := orderOf_dvd_iff_pow_eq_one.mp hd
    simpa [ω] using he
  · simpa [ω] using fun (h : IsOfFinOrder (t ^ n)) => ht (h.of_pow hn.ne')

open CoordinateClassesSpec PinskerCoordinatesSpec
open LiveModulusSpec (liveModulusPrimes)
attribute [local instance] phaseCoordinateMeasurableSpace

open private related_candidate comparisonCRT comparisonResidue_reduce comparisonResidue_add
  badCoordinate_eq_of_same from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CoordinateClasses
open private selfModulusEq from MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.RawCoordinates
open private phaseDifference_mul phaseDifference_inv phasePolynomial_translate from
  MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FiniteCoset

private def badDisplacement {B : Set Nat.Primes} (k : ℕ) (χ : ModelCharacter)
    (a : ZMod (comparisonModulus B k χ χ : ℕ)) : BadResidueCoordinates B χ.level :=
  fun p => if hp : p.val ∈ liveModulusPrimes B k χ.level then
    comparisonCRT k χ a ⟨p.val, hp⟩ else 0

private theorem residue_badDisplacement {B : Set Nat.Primes} (k : ℕ) (χ : ModelCharacter)
    (a : ZMod (comparisonModulus B k χ χ : ℕ)) :
    selfComparisonResidue k χ (badDisplacement k χ a) = a := by
  classical
  unfold selfComparisonResidue RawCoordinatesSpec.selfComparisonResidue
    RawCoordinatesSpec.liveCoordinateResidue
  have he : (fun p : liveModulusPrimes B k χ.level =>
      badDisplacement k χ a ⟨p.val, (Finset.mem_filter.mp p.prop).2⟩) =
      comparisonCRT k χ a := by
    funext p
    simp [badDisplacement, p.prop]
  rw [he]
  simp [comparisonCRT]

private theorem badDisplacement_allowed {B : Set Nat.Primes} (k : ℕ) (χ : ModelCharacter)
    {a : ZMod (comparisonModulus B k χ χ : ℕ)}
    (ha : IsAllowedDisplacement (comparisonModulus B k χ χ) a)
    (z : BadResidueCoordinates B χ.level) :
    SameBadPrimeResidues z (z + badDisplacement k χ a) := by
  intro p
  by_cases hp : p.val ∈ liveModulusPrimes B k χ.level
  · have hd : p.val.val ∣ (comparisonModulus B k χ χ : ℕ) := by
      rw [← selfModulusEq B k χ]
      exact (ComplexShiftLimits.primeDvdLiveModulus B k χ.level p.val).2 hp
    rw [← comparisonResidue_reduce (k := k) (χ := χ) z hp,
      ← comparisonResidue_reduce (k := k) (χ := χ) (z + badDisplacement k χ a) hp,
      comparisonResidue_add, residue_badDisplacement]
    change (ZMod.castHom hd (ZMod p.val.val)) _ =
      (ZMod.castHom hd (ZMod p.val.val)) (_ + _)
    rw [map_add]
    exact (add_zero _).symm.trans (congrArg (_ + ·) (ha p.val hd).symm)
  · simp [badDisplacement, hp]

private theorem badDisplacement_unique {B : Set Nat.Primes} (k : ℕ) (χ : ModelCharacter)
    {z z' : BadResidueCoordinates B χ.level} (hr : SameBadPrimeResidues z z') :
    z' = z + badDisplacement k χ (selfComparisonResidue k χ z' - selfComparisonResidue k χ z) := by
  classical
  funext p
  by_cases hp : p.val ∈ liveModulusPrimes B k χ.level
  · have he (v : BadResidueCoordinates B χ.level) :
        comparisonCRT k χ (selfComparisonResidue k χ v) ⟨p.val, hp⟩ = v p := by
      simp [comparisonCRT, selfComparisonResidue, RawCoordinatesSpec.selfComparisonResidue,
        RawCoordinatesSpec.liveCoordinateResidue]
    simp only [Pi.add_apply, badDisplacement, dite_eq_left hp, map_sub, Pi.sub_apply, he]
    abel
  · simpa [badDisplacement, hp] using (badCoordinate_eq_of_same (k := k) hr hp).symm

private theorem leadingDifference_mul (n : ℕ) (P Q : Path Circle) :
    leadingDifference n (P * Q) = leadingDifference n P * leadingDifference n Q := by
  unfold leadingDifference TopCoordinatesSpec.leadingDifference
  exact congrFun (phaseDifference_mul P Q n) 0

private theorem leadingDifference_div (n : ℕ) (P Q : Path Circle) :
    leadingDifference n (P / Q) = leadingDifference n P / leadingDifference n Q := by
  unfold leadingDifference TopCoordinatesSpec.leadingDifference
  rw [div_eq_mul_inv]
  exact congrFun ((phaseDifference_mul P Q⁻¹ n).trans
    (congrArg (iteratedPhaseDifference n P * ·) (phaseDifference_inv Q n))) 0

private theorem polynomial_mul {n : ℕ} {P Q : Path Circle}
    (hP : IsPhasePolynomial n P) (hQ : IsPhasePolynomial n Q) :
    IsPhasePolynomial n (P * Q) := by
  unfold IsPhasePolynomial TopCoordinatesSpec.IsPhasePolynomial at *
  exact (phaseDifference_mul P Q (n + 1)).trans (congrArg₂ (· * ·) hP hQ |>.trans (one_mul _))

private theorem polynomial_div {n : ℕ} {P Q : Path Circle}
    (hP : IsPhasePolynomial n P) (hQ : IsPhasePolynomial n Q) :
    IsPhasePolynomial n (P / Q) := by
  unfold IsPhasePolynomial TopCoordinatesSpec.IsPhasePolynomial at *
  rw [div_eq_mul_inv]
  exact (phaseDifference_mul P Q⁻¹ (n + 1)).trans <|
    (congrArg (iteratedPhaseDifference (n + 1) P * ·) (phaseDifference_inv Q (n + 1))).trans
      ((congrArg₂ (fun x y : Path Circle => x * y⁻¹) hP hQ).trans (by simp))

private theorem lowerDegree {k : ℕ} {P : Path Circle}
    (h : iteratedPhaseDifference k P = 1) (hk : 0 < k) :
    IsPhasePolynomial (k - 1) P := by
  change iteratedPhaseDifference (k - 1 + 1) P = 1
  rwa [Nat.sub_add_cancel hk]

open private path_eq_const from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.BinomialPhases

private theorem topDifference_eq_const {k : ℕ} {P : Path Circle}
    (h : IsPhasePolynomial k P) : iteratedPhaseDifference k P = fun _ => leadingDifference k P := by
  apply path_eq_const
  change unitPhaseDifference (iteratedPhaseDifference k P) = 1
  exact (Function.iterate_succ_apply' TopCoordinatesSpec.unitPhaseDifference k P).symm.trans h

private theorem candidate_map_eq {B : Set Nat.Primes} (k : ℕ) (χ : ModelCharacter)
    {a : ZMod (comparisonModulus B k χ χ : ℕ)} {Q : Path Circle} {w : Phase}
    (hc : (a, Q) ∈ comparisonCandidates B k χ χ w w)
    (z : BadResidueCoordinates B χ.level) (A : Fin (k + 1) → Circle)
    (n : ℤ) (hn : (n : ZMod (comparisonModulus B k χ χ : ℕ)) = selfComparisonResidue k χ z) :
    let P' : Path Circle := binomialPhase A * fun h => Q (h + n)
    let A' (j : Fin (k + 1)) := leadingDifference j.val P'
    phaseCoordinatesRelated k χ w z (z + badDisplacement k χ a)
      (binomialPhase A) (binomialPhase A') ∧
    ∀ j, A' j = A j * leadingDifference j.val (fun h => Q (h + n)) := by
  dsimp only
  let Q' : Path Circle := fun h => Q (h + n)
  let P' := binomialPhase A * Q'
  have hP' : IsPhasePolynomial k P' :=
    polynomial_mul (ComplexShiftLimits.binomialPhaseCoordinates k A).1
      (phasePolynomial_translate hc.2.1 n).1
  have hex : P' = binomialPhase (fun j : Fin (k + 1) => leadingDifference j.val P') := by
    obtain ⟨A', hA', _⟩ := (ComplexShiftLimits.phasePolynomialExpansion k P').1 hP'
    conv_lhs => rw [hA']
    congr 1
    funext j
    rw [hA']
    exact ((ComplexShiftLimits.binomialPhaseCoordinates k A').2 j).symm
  refine ⟨?_, fun j => ?_⟩
  · rw [← hex]
    refine ⟨badDisplacement_allowed k χ hc.1 z, ?_⟩
    dsimp only
    intro h hu
    change P' h / binomialPhase A h = comparisonRatio B k χ χ w w
      (selfComparisonResidue k χ (z + badDisplacement k χ a) - selfComparisonResidue k χ z)
      (selfComparisonResidue k χ z + h)
    have hdiff : selfComparisonResidue k χ (z + badDisplacement k χ a) -
        selfComparisonResidue k χ z = a := by
      rw [comparisonResidue_add, residue_badDisplacement, add_sub_cancel_left]
    have hcast : ((h + n : ℤ) : ZMod (comparisonModulus B k χ χ : ℕ)) =
        selfComparisonResidue k χ z + h := by
      rw [Int.cast_add, hn, add_comm]
    have hval := hc.2.2 (h + n) (hcast.symm ▸ hu)
    calc
      P' h / binomialPhase A h = Q (h + n) := mul_div_cancel_left _ _
      _ = _ := (congrArg (fun x => comparisonRatio B k χ χ w w a x) hcast |> hval.trans).trans
        (congrArg (fun x => comparisonRatio B k χ χ w w x _) hdiff.symm)
  · rw [leadingDifference_mul]
    exact congrArg (· * _) ((ComplexShiftLimits.binomialPhaseCoordinates k A).2 j)

private theorem badDisplacement_extend {B : Set Nat.Primes} (a : RadialLogWeights B)
    (r : ℕ+) (χ : ModelCharacter) (w : Phase) (d : ℕ+) (β : ℝ)
    (ρ : ProbabilityMeasure Circle) (k : ℕ)
    (v : ZMod (comparisonModulus B k χ χ : ℕ)) :
    SpectralDataSpec.extendLiveDisplacement a (.moving r χ w d β ρ) k
        (ZMod.ringEquivCongr (selfModulusEq B k χ).symm v) =
      (0, badDisplacement k χ v) := by
  classical
  unfold SpectralDataSpec.extendLiveDisplacement
  refine Prod.ext rfl (funext fun p => ?_)
  by_cases hp : p.val ∈ liveModulusPrimes B k χ.level
  · simp [RawCoordinatesSpec.coordinateConductor, badDisplacement, hp, comparisonCRT,
      ZMod.ringEquivCongr_symm]
  · simp [RawCoordinatesSpec.coordinateConductor, badDisplacement, hp]

private theorem phaseRelated_penultimate {B : Set Nat.Primes} {k : ℕ} (hk : 0 < k)
    {χ : ModelCharacter} {w : Phase} {z z' : BadResidueCoordinates B χ.level}
    {A A' : Fin (k + 1) → Circle} (ht : topCoefficient A = topCoefficient A')
    (hr : phaseCoordinatesRelated k χ w z z' (binomialPhase A) (binomialPhase A')) :
    ∃ Q : Path Circle,
      (selfComparisonResidue k χ z' - selfComparisonResidue k χ z, Q) ∈
        comparisonCandidates B k χ χ w w ∧
      iteratedPhaseDifference k Q = 1 ∧
      A' ⟨k - 1, by omega⟩ = A ⟨k - 1, by omega⟩ * leadingDifference (k - 1) Q := by
  let n : ℤ := (selfComparisonResidue k χ z).val
  have hn : (n : ZMod (comparisonModulus B k χ χ : ℕ)) = selfComparisonResidue k χ z := by
    simp [n]
  let P := binomialPhase A
  let P' := binomialPhase A'
  let R : Path Circle := P' / P
  let Q : Path Circle := fun i => R (i + -n)
  have hR : IsPhasePolynomial k R :=
    polynomial_div (ComplexShiftLimits.binomialPhaseCoordinates k A').1
      (ComplexShiftLimits.binomialPhaseCoordinates k A).1
  have hRd : iteratedPhaseDifference k R = 1 := by
    rw [topDifference_eq_const hR]
    have he : leadingDifference k R = 1 := by
      rw [leadingDifference_div]
      change leadingDifference k (binomialPhase A') / leadingDifference k (binomialPhase A) = 1
      rw [show leadingDifference k (binomialPhase A') = topCoefficient A' from
            (ComplexShiftLimits.binomialPhaseCoordinates k A').2 (Fin.last k),
          show leadingDifference k (binomialPhase A) = topCoefficient A from
            (ComplexShiftLimits.binomialPhaseCoordinates k A).2 (Fin.last k), ht, div_self']
    exact funext fun _ => he
  have hQt := phasePolynomial_translate (lowerDegree hRd hk) (-n)
  have hQd : iteratedPhaseDifference k Q = 1 := by
    have h := hQt.1
    change iteratedPhaseDifference (k - 1 + 1) Q = 1 at h
    rwa [Nat.sub_add_cancel hk] at h
  refine ⟨Q, ?_, hQd, ?_⟩
  · simpa only [Q, R, P', P, Pi.div_apply, sub_eq_add_neg] using related_candidate hr hn
  · rw [hQt.2, leadingDifference_div]
    change _ = _ * (leadingDifference (k - 1) (binomialPhase A') /
      leadingDifference (k - 1) (binomialPhase A))
    rw [show leadingDifference (k - 1) (binomialPhase A') = A' ⟨k - 1, by omega⟩ from
          (ComplexShiftLimits.binomialPhaseCoordinates k A').2 ⟨k - 1, by omega⟩,
        show leadingDifference (k - 1) (binomialPhase A) = A ⟨k - 1, by omega⟩ from
          (ComplexShiftLimits.binomialPhaseCoordinates k A).2 ⟨k - 1, by omega⟩,
        mul_div_cancel]

private theorem phaseRelated_of_candidate {B : Set Nat.Primes} {k : ℕ} (hk : 0 < k)
    {χ : ModelCharacter} {w : Phase}
    {v : ZMod (comparisonModulus B k χ χ : ℕ)} {Q : Path Circle}
    (hc : (v, Q) ∈ comparisonCandidates B k χ χ w w)
    (ht : iteratedPhaseDifference k Q = 1)
    (z : BadResidueCoordinates B χ.level) (A : Fin (k + 1) → Circle) :
    let n : ℤ := (selfComparisonResidue k χ z).val
    let A' (j : Fin (k + 1)) := A j * leadingDifference j.val (fun h => Q (h + n))
    phaseCoordinatesRelated k χ w z (z + badDisplacement k χ v)
      (binomialPhase A) (binomialPhase A') ∧
      topCoefficient A' = topCoefficient A ∧
      A' ⟨k - 1, by omega⟩ = A ⟨k - 1, by omega⟩ * leadingDifference (k - 1) Q := by
  intro n A'
  have hn : (n : ZMod (comparisonModulus B k χ χ : ℕ)) = selfComparisonResidue k χ z := by
    simp [n]
  obtain ⟨h, he⟩ := candidate_map_eq k χ hc z A n hn
  have hA' : (fun j : Fin (k + 1) =>
      leadingDifference j.val (binomialPhase A * fun h => Q (h + n))) = A' := funext he
  rw [hA'] at h
  have htop : leadingDifference k Q = 1 := congrFun ht 0
  refine ⟨h, ?_, ?_⟩
  · change A (Fin.last k) * leadingDifference k (fun h => Q (h + n)) = A (Fin.last k)
    rw [(phasePolynomial_translate hc.2.1 n).2, htop, mul_one]
  · exact congrArg (_ * ·) (phasePolynomial_translate (lowerDegree ht hk) n).2

private theorem monomial_change {B : Set Nat.Primes} {a : RadialLogWeights B}
    {phase : PhaseModelData} (ω : ResidueCharacter a phase) (b : ℤ)
    {C C' : RawCoordinates a phase} {q : RawResidueCoordinates a phase × Circle}
    (hz : C'.1 = C.1 + q.1)
    (hA : penultimate phase C'.2 = penultimate phase C.2 * q.2) :
    monomial ω b C' = monomial ω b C * (ω.val q.1 * q.2 ^ b) := by
  simp only [monomial, hz, hA, AddChar.map_add_eq_mul, mul_zpow]
  ac_rfl

private theorem movingSpectralPairs {B : Set Nat.Primes} (a : RadialLogWeights B)
    (r : ℕ+) (χ : ModelCharacter) (w : Phase) (d : ℕ+) (β : ℝ)
    (ρ : ProbabilityMeasure Circle) (k : ℕ+)
    (q : RawResidueCoordinates a (.moving r χ w d β ρ) × Circle) :
    q ∈ SpectralDataSpec.spectralPairs a (.moving r χ w d β ρ) k ↔
      ∃ c ∈ comparisonCandidates B k χ χ w w,
        iteratedPhaseDifference k c.2 = 1 ∧
        q = ((0, badDisplacement k χ c.1), leadingDifference ((k : ℕ) - 1) c.2) := by
  unfold SpectralDataSpec.spectralPairs selfTestPairs
  dsimp only
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨c, hc.1, hc.2, Prod.ext (badDisplacement_extend a r χ w d β ρ k c.1) rfl⟩
  · rintro ⟨c, hc, ht, rfl⟩
    exact ⟨c, ⟨hc, ht⟩, Prod.ext (badDisplacement_extend a r χ w d β ρ k c.1) rfl⟩

theorem classDescent : classDescentStatement := by
  intro B a phase k t ω b hk hroot
  cases phase with
  | haar => exact (Nat.lt_irrefl 0 hroot).elim
  | fixed r χ w f η => exact (Nat.ne_of_gt k.pos hk.symm).elim
  | moving r χ w d β ρ =>
    let phase := PhaseModelData.moving r χ w d β ρ
    let m := coordinateDegree phase
    have hm : 0 < m := by
      change 0 < RawCoordinatesSpec.coordinateDegree (.moving r χ w d β ρ)
      have hk' : m = (k : ℕ) := hk
      exact Nat.lt_of_lt_of_le k.pos (le_of_eq hk'.symm)
    have he : k = (⟨m, hm⟩ : ℕ+) := Subtype.ext hk.symm
    rw [he]
    let k₀ : ℕ+ := ⟨m, hm⟩
    change Allowed k₀ ω b ↔ _
    constructor
    · intro allowed C C' hC hC' hr
      have htop : topCoefficient C.2 = topCoefficient C'.2 :=
        (Option.some.inj (hC t rfl)).trans (Option.some.inj (hC' t rfl)).symm
      obtain ⟨Q, hQ, hQt, hp⟩ := phaseRelated_penultimate hm htop hr.2
      let v := selfComparisonResidue m χ C'.1.2 - selfComparisonResidue m χ C.1.2
      let q : RawResidueCoordinates a phase × Circle :=
        ((0, badDisplacement m χ v), leadingDifference (m - 1) Q)
      have hq : q ∈ SpectralDataSpec.spectralPairs a phase k₀ :=
        (movingSpectralPairs a r χ w d β ρ k₀ q).2 ⟨(v, Q), hQ, hQt, rfl⟩
      have hz : C'.1 = C.1 + q.1 := Prod.ext
        (by simpa [q] using hr.1.symm) (badDisplacement_unique m χ hr.2.1)
      have hpen : penultimate phase C'.2 = penultimate phase C.2 * q.2 := by
        unfold penultimate
        change (if h : 0 < m then C'.2 ⟨m - 1, Nat.lt_succ_of_le (Nat.sub_le m 1)⟩ else 1) =
          (if h : 0 < m then C.2 ⟨m - 1, Nat.lt_succ_of_le (Nat.sub_le m 1)⟩ else 1) * _
        simpa only [dite_eq_left hm, q] using hp
      rw [monomial_change ω b hz hpen, allowed q hq, mul_one]
    · intro desc q hq
      obtain ⟨⟨v, Q⟩, hQ, hQt, rfl⟩ := (movingSpectralPairs a r χ w d β ρ k₀ q).1 hq
      let C : RawCoordinates a phase := (0, fun _ => t)
      let n : ℤ := (selfComparisonResidue m χ C.1.2).val
      let A' (j : Fin (m + 1)) := C.2 j * leadingDifference j.val (fun h => Q (h + n))
      let C' : RawCoordinates a phase := (C.1 + (0, badDisplacement m χ v), A')
      obtain ⟨hr, htop, hp⟩ := phaseRelated_of_candidate hm hQ hQt C.1.2 C.2
      have hC : InFibre (some t) C := by intro u hu; cases hu; rfl
      have hC' : InFibre (some t) C' := by
        intro u hu
        cases hu
        exact congrArg some htop
      have hrel : rawCoordinateRelation a phase C C' := ⟨(add_zero _).symm, hr⟩
      have hpen : penultimate phase C'.2 =
          penultimate phase C.2 * leadingDifference (m - 1) Q := by
        unfold penultimate
        change (if h : 0 < m then C'.2 ⟨m - 1, Nat.lt_succ_of_le (Nat.sub_le m 1)⟩ else 1) =
          (if h : 0 < m then C.2 ⟨m - 1, Nat.lt_succ_of_le (Nat.sub_le m 1)⟩ else 1) * _
        simpa only [dite_eq_left hm] using hp
      have hd := desc C C' hC hC' hrel
      let q : RawResidueCoordinates a phase × Circle :=
        ((0, badDisplacement m χ v), leadingDifference (m - 1) Q)
      rw [monomial_change ω b (C := C) (C' := C') (q := q) rfl hpen] at hd
      exact mul_left_cancel (hd.symm.trans (mul_one _).symm)

open private measurable_leadingDifference measurable_comparisonResidue from
  MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CoordinateClasses

private def rawResidueHom {B : Set Nat.Primes} (a : RadialLogWeights B)
    (phase : PhaseModelData) : ProfiniteInt →+ RawResidueCoordinates a phase where
  toFun := rawResidueProjection a phase
  map_zero' := Prod.ext (funext fun _ => rfl) (funext fun _ => map_zero _)
  map_add' _ _ := Prod.ext (funext fun _ => rfl) (funext fun _ => map_add _ _ _)

private theorem continuous_rawResidueHom {B : Set Nat.Primes} (a : RadialLogWeights B)
    (phase : PhaseModelData) : Continuous (rawResidueHom a phase) := by
  apply Continuous.prodMk
  · exact continuous_pi fun p => continuous_apply p.val.val
  · apply continuous_pi
    intro p
    let e := badPrimeExponent (coordinateConductor phase) p.val
    let : NeZero (p.val.val ^ e) := ⟨pow_ne_zero _ p.val.prop.ne_zero⟩
    change Continuous (fun z : ProfiniteInt => LocalUniformity.Compatible.residue p.val.val e (z p.val))
    simp_rw [← OrdinaryV89.ProfiniteInt.residue_at_prime_power]
    exact OrdinaryV89.ProfiniteInt.continuous_residue _

private theorem rawResidueHom_surjective {B : Set Nat.Primes} (a : RadialLogWeights B)
    (phase : PhaseModelData) : Function.Surjective (rawResidueHom a phase) := by
  classical
  intro x
  let z (p : Nat.Primes) : OrdinaryV89.PrimeIntegers p :=
    if hb : p ∈ B then (x.2 ⟨p, hb⟩).val
    else if ha : ActiveGoodPrime a phase ⟨p, hb⟩ then x.1 ⟨⟨p, hb⟩, ha⟩ else 0
  refine ⟨z, Prod.ext (funext fun p => ?_) (funext fun p => ?_)⟩
  · change z p.val.val = x.1 p
    simp [z, p.val.prop, p.prop]
  · let e := badPrimeExponent (coordinateConductor phase) p.val
    let : NeZero (p.val.val ^ e) := ⟨pow_ne_zero _ p.val.prop.ne_zero⟩
    change LocalUniformity.Compatible.residue p.val.val e (z p.val) = x.2 p
    dsimp only [z]
    rw [dite_eq_left p.prop, map_natCast, ZMod.natCast_zmod_val]

open Topology in
private theorem descendResidueCharacter {B : Set Nat.Primes} (a : RadialLogWeights B)
    (phase : PhaseModelData) (ψ : AddChar ProfiniteInt Circle) (hψ : Continuous ψ)
    (hker : ∀ z, rawResidueHom a phase z = 0 → ψ z = 1) :
    ∃ ω : ResidueCharacter a phase, ∀ z, ω.val (rawResidueHom a phase z) = ψ z := by
  classical
  let R := rawResidueHom a phase
  have hsurj : Function.Surjective R := rawResidueHom_surjective a phase
  have heq {z z' : ProfiniteInt} (h : R z = R z') : ψ z = ψ z' := by
    have e : R (z - z') = 0 := by rw [map_sub, h, sub_self]
    have hsum : z - z' + z' = z := sub_add_cancel _ _
    calc
      ψ z = ψ (z - z' + z') := congrArg ψ hsum.symm
      _ = ψ (z - z') * ψ z' := AddChar.map_add_eq_mul _ _ _
      _ = ψ z' := by rw [hker _ e, one_mul]
  let s (x : RawResidueCoordinates a phase) := (hsurj x).choose
  have hs (x : RawResidueCoordinates a phase) : R (s x) = x := (hsurj x).choose_spec
  let χ : AddChar (RawResidueCoordinates a phase) Circle :=
    { toFun := fun x => ψ (s x)
      map_zero_eq_one' := (heq ((hs 0).trans (map_zero R).symm)).trans (AddChar.map_zero_eq_one ψ)
      map_add_eq_mul' := fun x y => (heq ((hs (x + y)).trans
          (by rw [map_add, hs, hs]))).trans (AddChar.map_add_eq_mul _ _ _) }
  have hχ (z : ProfiniteInt) : χ (R z) = ψ z := heq (hs (R z))
  have hq : IsQuotientMap R :=
    IsQuotientMap.of_surjective_continuous hsurj (continuous_rawResidueHom a phase)
  exact ⟨⟨χ, hq.continuous_iff.mpr (by simpa only [Function.comp_def, hχ] using hψ)⟩, hχ⟩

/-- The Fourier character in a monomial that factors through the retained
residue projection is itself a character of that projection. -/
private theorem descendedCharacter_of_ae_monomial {L : Type*} [MeasurableSpace L]
    (ν : Measure L) [IsProbabilityMeasure ν]
    {B : Set Nat.Primes} (a : RadialLogWeights B) (phase : PhaseModelData)
    (ψ : AddChar ProfiniteInt Circle) (hψ : Continuous ψ)
    (C : ℂ) (hC : C ≠ 0) (u : L → Circle)
    (f : RawResidueCoordinates a phase → L → ℂ)
    (he : ∀ᵐ x ∂residueHaar.prod ν,
      f (rawResidueHom a phase x.1) x.2 = C * (ψ x.1 : ℂ) * (u x.2 : ℂ)) :
    ∃ ω : ResidueCharacter a phase, ∀ z, ω.val (rawResidueHom a phase z) = ψ z := by
  refine descendResidueCharacter a phase ψ hψ (fun z hz => ?_)
  have h := (ResidueHaar.translationInvariant z).prod (MeasurePreserving.id ν)
  have h' := h.quasiMeasurePreserving.ae he
  have ha : ∀ᵐ x ∂residueHaar.prod ν, ψ z = 1 := by
    filter_upwards [h', he] with x hx hy
    change f (rawResidueHom a phase (z + x.1)) x.2 =
      C * (ψ (z + x.1) : ℂ) * (u x.2 : ℂ) at hx
    rw [map_add, hz, zero_add, AddChar.map_add_eq_mul, Circle.coe_mul] at hx
    have hmul := hx.symm.trans hy
    apply Circle.coe_injective
    rw [Circle.coe_one]
    have hh := mul_left_cancel₀ hC (mul_right_cancel₀ (Circle.coe_ne_zero _) hmul)
    exact mul_right_cancel₀ (Circle.coe_ne_zero _) (hh.trans (one_mul _).symm)
  exact ha.exists.elim (fun _ h => h)

private theorem fixedLaw_pushforward {B : Set Nat.Primes} (a : RadialLogWeights B)
    (r : ℕ+) (χ : ModelCharacter) (w : Phase) (d : ℕ+) (β : ℝ)
    (ρ : ProbabilityMeasure Circle) (t : Circle) :
    let phase := PhaseModelData.moving r χ w d β ρ
    let k := coordinateDegree phase
    let R (x : ProfiniteInt × (Fin k → Circle)) : RawCoordinates a phase :=
      (rawResidueHom a phase x.1, Fin.snoc x.2 t)
    MeasurePreserving R (LeadingErgodicSpec.lowerLaw k) (rawFixedLaw a phase t) := by
  intro phase k R
  have hZ : Measurable (rawResidueHom a phase) :=
    (continuous_rawResidueHom a phase).measurable
  refine ⟨hZ.comp measurable_fst |>.prodMk (Measurable.of_eval fun j => ?_), ?_⟩
  · induction j using Fin.lastCases with
    | last => simpa only [R, Fin.snoc_last] using measurable_const
    | cast i => simpa only [R, Fin.snoc_castSucc, Function.comp_def] using
        (measurable_pi_apply i).comp (measurable_snd :
          Measurable (Prod.snd : ProfiniteInt × (Fin k → Circle) → _))
  · unfold rawFixedLaw
    rw [ComplexShiftLimits.maskBackgroundKernelApply, Measure.map_map]
    · congr 1
      funext x
      change (rawResidueHom a phase x.1, Fin.snoc x.2 t) =
        (rawResidueProjection a phase x.1,
          fun j => leadingDifference j.val (AbstractMaskSpec.maskedPolynomial t x.2))
      refine Prod.ext rfl (funext fun j => ?_)
      exact ((ComplexShiftLimits.binomialPhaseCoordinates k _).2 j).symm
    · exact (hZ.comp measurable_fst).prodMk
        (Measurable.of_eval fun j => (measurable_leadingDifference j.val).comp measurable_snd)
    · exact measurable_fst.prodMk ((AbstractMaskSpec.measurable_maskedPolynomial k).comp
        (measurable_const.prodMk measurable_snd))

local instance : (ShiftLimits.ProcessSpec.circleHaar : Measure Circle).IsHaarMeasure :=
  by change (Measure.haarMeasure _).IsHaarMeasure; infer_instance

private theorem movingWitness {B : Set Nat.Primes} (a : RadialLogWeights B)
    (r : ℕ+) (χ : ModelCharacter) (w : Phase) (d : ℕ+) (β : ℝ)
    (ρ : ProbabilityMeasure Circle) (t : Circle)
    (k : ℕ+) (hk : coordinateDegree (.moving r χ w d β ρ) = k)
    (q : RawResidueCoordinates a (.moving r χ w d β ρ) × Circle)
    (hq : q ∈ SpectralDataSpec.spectralPairs a (.moving r χ w d β ρ) k) :
    let phase := PhaseModelData.moving r χ w d β ρ
    ∃ W : RawCoordinates a phase → RawCoordinates a phase,
      MeasurePreserving W (rawFixedLaw a phase t) (rawFixedLaw a phase t) ∧
      ∀ C, InFibre (some t) C →
        InFibre (some t) (W C) ∧ rawCoordinateRelation a phase C (W C) ∧
        (W C).1 = C.1 + q.1 ∧ penultimate phase (W C).2 = penultimate phase C.2 * q.2 := by
  intro phase
  let m := coordinateDegree phase
  have hm : 0 < m := by
    change 0 < RawCoordinatesSpec.coordinateDegree (.moving r χ w d β ρ)
    have hk' : m = (k : ℕ) := hk
    exact Nat.lt_of_lt_of_le k.pos (le_of_eq hk'.symm)
  have he : k = (⟨m, hm⟩ : ℕ+) := Subtype.ext hk.symm
  rw [he] at hq
  obtain ⟨⟨v, Q⟩, hQ, hQt, rfl⟩ :=
    (movingSpectralPairs a r χ w d β ρ ⟨m, hm⟩ q).1 hq
  let u : RawResidueCoordinates a phase := (0, badDisplacement m χ v)
  let G (z : RawResidueCoordinates a phase) (j : Fin (m + 1)) : Circle :=
    leadingDifference j.val (fun h => Q (h + (selfComparisonResidue m χ z.2).val))
  have hG (j : Fin (m + 1)) : Measurable (fun z => G z j) :=
    (measurable_of_countable (fun e : ZMod (comparisonModulus B m χ χ : ℕ) =>
      leadingDifference j.val (fun h => Q (h + e.val)))).comp
      (measurable_comparisonResidue m χ |>.comp measurable_snd)
  let W (C : RawCoordinates a phase) : RawCoordinates a phase := (C.1 + u, C.2 * G C.1)
  refine ⟨W, ?_, ?_⟩
  · obtain ⟨U, hU⟩ := rawResidueHom_surjective a phase u
    let R (x : ProfiniteInt × (Fin m → Circle)) : RawCoordinates a phase :=
      (rawResidueHom a phase x.1, Fin.snoc x.2 t)
    have hR : MeasurePreserving R (LeadingErgodicSpec.lowerLaw m) (rawFixedLaw a phase t) :=
      fixedLaw_pushforward a r χ w d β ρ t
    let g (z : ProfiniteInt) (j : Fin m) := G (rawResidueHom a phase z) j.castSucc
    let H (x : ProfiniteInt × (Fin m → Circle)) := (U + x.1, g x.1 * x.2)
    have hH : MeasurePreserving H (LeadingErgodicSpec.lowerLaw m) (LeadingErgodicSpec.lowerLaw m) := by
      refine (ResidueHaar.translationInvariant U).skew_product
        (g := fun z (A : Fin m → Circle) => g z * A) ?_ ?_
      · apply Measurable.mul _ measurable_snd
        exact Measurable.of_eval fun j =>
          (hG j.castSucc).comp ((continuous_rawResidueHom a phase).measurable.comp measurable_fst)
      · exact ae_of_all _ fun z => (measurePreserving_mul_left _ (g z)).map_eq
    have hW : Measurable W :=
      (measurable_fst.add_const u).prodMk (measurable_snd.mul
        (Measurable.of_eval fun j => (hG j).comp measurable_fst))
    refine ⟨hW, ?_⟩
    rw [← hR.map_eq, Measure.map_map hW hR.measurable]
    have hcomm : W ∘ R = R ∘ H := by
      funext x
      apply Prod.ext
      · change rawResidueHom a phase x.1 + u = rawResidueHom a phase (U + x.1)
        rw [map_add, hU, add_comm]
      · funext j
        induction j using Fin.lastCases with
        | last =>
          have htG : G (R x).1 (Fin.last m) = 1 :=
            (phasePolynomial_translate hQ.2.1 _).2.trans (congrFun hQt 0)
          change Fin.snoc (α := fun _ => Circle) x.2 t (Fin.last m) * G (R x).1 (Fin.last m) =
            Fin.snoc (α := fun _ => Circle) (g x.1 * x.2) t (Fin.last m)
          rw [Fin.snoc_last, Fin.snoc_last, htG, mul_one]
        | cast i =>
          change Fin.snoc (α := fun _ => Circle) x.2 t i.castSucc * G (R x).1 i.castSucc =
            Fin.snoc (α := fun _ => Circle) (g x.1 * x.2) t i.castSucc
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact mul_comm _ _
    rw [hcomm, ← Measure.map_map hR.measurable hH.measurable, hH.map_eq]
  · intro C hC
    obtain ⟨hr, ht, hp⟩ := phaseRelated_of_candidate hm hQ hQt C.1.2 C.2
    refine ⟨fun v hv => (congrArg some ht).trans (hC v hv),
      ⟨(add_zero _).symm, hr⟩, rfl, ?_⟩
    unfold penultimate
    change (if h : 0 < m then (W C).2 ⟨m - 1, Nat.lt_succ_of_le (Nat.sub_le m 1)⟩ else 1) =
      (if h : 0 < m then C.2 ⟨m - 1, Nat.lt_succ_of_le (Nat.sub_le m 1)⟩ else 1) * _
    simp only [dite_eq_left hm]
    exact hp

theorem spectralWitnesses : spectralWitnessesStatement := by
  intro B a phase k t hk hroot q hq
  cases phase with
  | haar => exact (Nat.lt_irrefl 0 hroot).elim
  | fixed r χ w f η => exact (Nat.ne_of_gt k.pos hk.symm).elim
  | moving r χ w d β ρ => exact movingWitness a r χ w d β ρ t k hk q hq

/-- Almost-everywhere agreement with a class function forces the pointwise
character test, by applying the agreement before and after each witness. -/
theorem allowed_of_ae_classFunction {B : Set Nat.Primes} (a : RadialLogWeights B)
    (phase : PhaseModelData) (k : ℕ+) (t : Circle) (ω : ResidueCharacter a phase) (b : ℤ)
    (hk : coordinateDegree phase = k) (hr : 0 < phaseModelRootOrder phase)
    [IsProbabilityMeasure (rawFixedLaw a phase t)]
    (ht : ∀ᵐ C ∂rawFixedLaw a phase t, InFibre (some t) C)
    {f : RawCoordinates a phase → Circle}
    (hclass : ∀ C C', InFibre (some t) C → InFibre (some t) C' →
      rawCoordinateRelation a phase C C' → f C = f C')
    (he : monomial ω b =ᵐ[rawFixedLaw a phase t] f) : Allowed k ω b := by
  intro q hq
  obtain ⟨W, hW, h⟩ := spectralWitnesses B a phase k t hk hr q hq
  have ha := hW.quasiMeasurePreserving.ae_eq_comp he
  have hc : ∀ᵐ C ∂rawFixedLaw a phase t, ω.val q.1 * q.2 ^ b = 1 := by
    filter_upwards [ht, he, ha] with C hC he₀ he₁
    obtain ⟨hWC, hrel, hz, hA⟩ := h C hC
    have hmon : monomial ω b (W C) = monomial ω b C :=
      he₁.trans ((hclass C (W C) hC hWC hrel).symm.trans he₀.symm)
    exact mul_left_cancel ((monomial_change ω b hz hA).symm.trans (hmon.trans (mul_one _).symm))
  exact hc.exists.elim (fun _ h => h)

/-- The character and penultimate coefficient have the claimed multiplier on
the fixed fibre, including the constant-polynomial and Haar cases. -/
theorem monomial_step {B : Set Nat.Primes} {a : RadialLogWeights B} {phase : PhaseModelData}
    (ω : ResidueCharacter a phase) (b : ℤ) (t : Circle) (C : RawCoordinates a phase)
    (hb : coordinateDegree phase = 0 → b = 0)
    (ht : 0 < coordinateDegree phase → InFibre (some t) C) :
    monomial ω b (coordinateShift C) = (ω.val 1 * t ^ b) * monomial ω b C := by
  have hres : (coordinateShift C).1 = C.1 + 1 := rfl
  unfold monomial
  rw [hres, AddChar.map_add_eq_mul]
  by_cases hk : 0 < coordinateDegree phase
  · have hpen : penultimate phase (coordinateShift C).2 = penultimate phase C.2 * t := by
      cases phase with
      | haar => exact (Nat.lt_irrefl 0 hk).elim
      | fixed => exact (Nat.lt_irrefl 0 hk).elim
      | moving r χ w d β ρ =>
        let m := coordinateDegree (.moving r χ w d β ρ)
        have hm : 0 < m := hk
        let i : Fin (m + 1) := ⟨m - 1, Nat.lt_succ_of_le (Nat.sub_le m 1)⟩
        have hi : i.val < m := Nat.sub_lt hm (by decide)
        have hlast : (⟨i.val + 1, Nat.succ_lt_succ hi⟩ : Fin (m + 1)) = Fin.last m :=
          Fin.ext (Nat.sub_add_cancel hm)
        have he : C.2 (Fin.last m) = t := Option.some.inj (ht hk t rfl)
        unfold penultimate
        change (if h : 0 < m then updateCoefficients C.2 i else 1) =
          (if h : 0 < m then C.2 i else 1) * t
        simp only [dite_eq_left hm]
        change updateCoefficients (k := m) C.2 i = _
        simp only [updateCoefficients, dite_eq_left hi, hlast, he]
    rw [hpen, mul_zpow]
    ac_rfl
  · rw [hb (Nat.eq_zero_of_not_pos hk)]
    simp only [zpow_zero, one_mul, mul_comm]

open ProbabilityTheory
open private measurable_infiniteProduct from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ConditionOnKernel

/-- If an observed function equals a background function, averaging over the
independent conditional site laws gives a version depending only on those laws. -/
private theorem factorsThroughKernel_of_background {D : Type*} [MeasurableSpace D]
    (μ : Measure D) [IsFiniteMeasure μ]
    (κ : Kernel D (Path ℂ)) [IsMarkovKernel κ]
    (K : D → Path (ProbabilityMeasure ℂ))
    (hκ : ∀ d, κ d = Measure.infinitePi (fun i => (K d i : Measure ℂ)))
    {f : Path ℂ → ℂ} {g : D → ℂ} (hf : AEMeasurable f ((μ ⊗ₘ κ).snd))
    (he : (fun x : D × Path ℂ => f x.2) =ᵐ[μ ⊗ₘ κ] fun x => g x.1) :
    FactorsThroughKernel (μ ⊗ₘ κ) (K ∘ Prod.fst) (f ∘ Prod.snd) := by
  let f₀ := hf.mk f
  have hf₀ : Measurable f₀ := hf.measurable_mk
  have hff : (f ∘ Prod.snd) =ᵐ[μ ⊗ₘ κ] (f₀ ∘ Prod.snd) :=
    ae_of_ae_map measurable_snd.aemeasurable hf.ae_eq_mk
  let π : Kernel (Path (ProbabilityMeasure ℂ)) (Path ℂ) :=
    ⟨fun k => Measure.infinitePi (fun i => (k i : Measure ℂ)),
      measurable_subtype_coe.comp (measurable_infiniteProduct (fun i => measurable_pi_apply i))⟩
  let G (k : Path (ProbabilityMeasure ℂ)) := ∫ y, f₀ y ∂π k
  have hG : Measurable G := hf₀.stronglyMeasurable.integral_kernel.measurable
  have hgμ : ∀ᵐ d ∂μ, G (K d) = g d := by
    have h := Measure.ae_ae_of_ae_compProd (hff.symm.trans he)
    filter_upwards [h] with d hd
    have hp : π (K d) = κ d := (hκ d).symm
    change (∫ y, f₀ y ∂π (K d)) = g d
    rw [hp]
    change f₀ =ᵐ[κ d] fun _ => g d at hd
    rw [integral_congr_ae hd]
    simp
  refine ⟨G, hG, ?_⟩
  have hp : MeasurePreserving (Prod.fst : D × Path ℂ → D) (μ ⊗ₘ κ) μ :=
    ⟨measurable_fst, Measure.fst_compProd μ κ⟩
  exact he.trans (hp.quasiMeasurePreserving.ae_eq_comp (Filter.EventuallyEq.symm hgμ))


open AbstractMaskSpec

theorem frozenFactorsThroughKernel (M : ResidueMask) (r : ℕ+) (ρ : MaskNoise)
    (k : ℕ) (t : Circle) {f : Path ℂ → ℂ} {g : MaskBackground → ℂ}
    (hf : AEMeasurable f (frozenMaskLaw M r ρ k t : Measure (Path ℂ)))
    (he : (fun x : MaskBackground × Path ℂ => f x.2) =ᵐ[frozenMaskJointKernel M r ρ k t]
      fun x => g x.1) :
    FactorsThroughKernel (frozenMaskJointKernel M r ρ k t)
      (MaskPredictionSpec.rootedK M r ρ ∘ MaskPredictionSpec.rootedPath) (f ∘ Prod.snd) := by
  obtain ⟨hjoint, _⟩ := (ComplexShiftLimits.maskDisintegration M r ρ k).1 t
  have hpath := (ComplexShiftLimits.maskDisintegration M r ρ k).2.2
  have hm : (frozenMaskJointKernel M r ρ k t).snd =
      (frozenMaskLaw M r ρ k t : Measure (Path ℂ)) :=
    congrArg (fun κ : Kernel Circle (Path ℂ) => κ t)
      (ComplexShiftLimits.frozenMaskJointKernel_snd M r ρ k)
  let K (x : MaskBackground) (i : ℤ) : ProbabilityMeasure ℂ :=
    ⟨maskSiteKernel M r ρ i x, inferInstance⟩
  have hK : MaskPredictionSpec.rootedK M r ρ ∘ MaskPredictionSpec.rootedPath = K ∘ Prod.fst := by
    funext x i
    apply ProbabilityMeasure.toMeasure_injective
    change maskSiteKernel M r ρ i (ResidueSpec.translate 0 x.1.1, x.1.2) = _
    rw [show ResidueSpec.translate 0 x.1.1 = x.1.1 by simp [ResidueSpec.translate, ResidueSpec.diagonal]]
    rfl
  rw [hjoint, hK]
  exact factorsThroughKernel_of_background _ _ K hpath (hjoint ▸ (hm.symm ▸ hf)) (hjoint ▸ he)

theorem haarFactorsThroughKernel (M : ResidueMask) {f : Path ℂ → ℂ} {g : ProfiniteInt → ℂ}
    (hf : AEMeasurable f (haarMaskLaw M : Measure (Path ℂ)))
    (he : (fun x : ProfiniteInt × Path ℂ => f x.2) =ᵐ[(haarMaskJointLaw M : Measure _)]
      fun x => g x.1) :
    FactorsThroughKernel (haarMaskJointLaw M : Measure (ProfiniteInt × Path ℂ))
      (MaskPredictionSpec.haarK M ∘ MaskPredictionSpec.haarPath) (f ∘ Prod.snd) := by
  obtain ⟨hjoint, hpath⟩ := ComplexShiftLimits.haarMaskDisintegration M
  have hm : (haarMaskJointLaw M : Measure (ProfiniteInt × Path ℂ)).snd =
      (haarMaskLaw M : Measure (Path ℂ)) := ComplexShiftLimits.haarMaskJointLaw_observed M
  let K (z : ProfiniteInt) (i : ℤ) : ProbabilityMeasure ℂ :=
    ⟨haarMaskSiteKernel M i z, inferInstance⟩
  have hK : MaskPredictionSpec.haarK M ∘ MaskPredictionSpec.haarPath = K ∘ Prod.fst := by
    funext x i
    apply ProbabilityMeasure.toMeasure_injective
    change haarMaskSiteKernel M i (ResidueSpec.translate 0 x.1) = _
    rw [show ResidueSpec.translate 0 x.1 = x.1 by simp [ResidueSpec.translate, ResidueSpec.diagonal]]
    rfl
  rw [hjoint, hK]
  exact factorsThroughKernel_of_background _ _ K hpath (hjoint ▸ (hm.symm ▸ hf)) (hjoint ▸ he)


open Function LeadingErgodicSpec CharacterOrbitsSpec MaskStationarySpec
open ShiftLimits.ProcessSpec (circleHaar)
private theorem ae_eq_of_pull {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace E] [MeasurableEq E] {μ : Measure X} {ν : Measure Y}
    {R : X → Y} (hR : MeasurePreserving R μ ν) {f g : Y → E}
    (hf : AEMeasurable f ν) (hg : AEMeasurable g ν)
    (he : f ∘ R =ᵐ[μ] g ∘ R) : f =ᵐ[ν] g := by
  have he' := (hR.quasiMeasurePreserving.ae_eq_comp hf.ae_eq_mk).symm.trans
    (he.trans (hR.quasiMeasurePreserving.ae_eq_comp hg.ae_eq_mk))
  have hm : hf.mk f =ᵐ[ν] hg.mk g := by
    have hh := (ae_map_iff hR.measurable.aemeasurable
      (measurableSet_eq_fun hf.measurable_mk hg.measurable_mk)).2 he'
    exact hR.map_eq ▸ hh
  exact hf.ae_eq_mk.trans (hm.trans hg.ae_eq_mk.symm)


private theorem pullback_eigen {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {R : X → Y} {S : X → X} {T : Y → Y}
    (hR : MeasurePreserving R μ ν) (hS : MeasurePreserving S μ μ)
    (hcomm : Semiconj R S T) (F : Lp ℂ 2 ν) (lam : ℂ)
    (he : ∀ᵐ y ∂ν, F (T y) = lam * F y) :
    let f := Lp.compMeasurePreserving R hR F
    ∀ᵐ x ∂μ, f (S x) = lam * f x := by
  intro f
  have hf := Lp.coeFn_compMeasurePreserving F hR
  filter_upwards [hS.quasiMeasurePreserving.ae hf, hf, hR.quasiMeasurePreserving.ae he]
    with x h₁ h₂ h₃
  change f (S x) = F (R (S x)) at h₁
  change f x = F (R x) at h₂
  rw [h₁, hcomm x, h₃, h₂]

private theorem eigen_norm_one {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {S : X → X} (hS : MeasurePreserving S μ μ) (f : Lp ℂ 2 μ) (hf : f ≠ 0)
    {lam : ℂ} (he : ∀ᵐ x ∂μ, f (S x) = lam * f x) : ‖lam‖ = 1 := by
  have h : Lp.compMeasurePreserving S hS f = lam • f := by
    apply Lp.ext
    have he' : (fun x => f (S x)) =ᵐ[μ] (fun x => lam * f x) := he
    exact (Lp.coeFn_compMeasurePreserving f hS).trans (he'.trans (Lp.coeFn_smul lam f).symm)
  have hn := congrArg norm h
  rw [Lp.norm_compMeasurePreserving, norm_smul] at hn
  exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hf) (hn.symm.trans (one_mul _).symm)

private def lowerPenultimate (k : ℕ) (a : Fin k → Circle) : Circle :=
  if h : 0 < k then a ⟨k - 1, Nat.sub_lt h (by decide)⟩ else 1

private theorem lowerEigenfunction (k : ℕ) (t : Circle) (ht : AdmissibleTop k t)
    (F : Lp ℂ 2 (lowerLaw k)) (lam : ℂ) (hF : F ≠ 0)
    (he : ∀ᵐ x ∂lowerLaw k, F (lowerStep t x) = lam * F x) :
    ∃ (ψ : AddChar ProfiniteInt Circle), Continuous ψ ∧
      ∃ (b : ℤ) (c : ℂ), (k = 0 → b = 0) ∧ c ≠ 0 ∧
        lam = ((ψ (ResidueSpec.diagonal 1) * t ^ b : Circle) : ℂ) ∧
        (∀ᵐ x ∂lowerLaw k, F x = c * (ψ x.1 : ℂ) * (lowerPenultimate k x.2 ^ b : Circle)) := by
  let depth : ResidueFourierSpec.Depth := fun _ => none
  let deg : Fin 1 → ℕ := fun _ => k
  let T : Fin 1 → Circle := fun _ => t
  obtain ⟨e, _, hec, heμ, hproj⟩ := ResidueFourier.profiniteModel
  let index : LowerIndex deg ≃ Fin k :=
    { toFun := fun j => j.2
      invFun := fun j => ⟨0, j⟩
      left_inv := fun ⟨i, j⟩ => by rw [Subsingleton.elim i (0 : Fin 1)]
      right_inv := fun _ => rfl }
  let q := MeasurableEquiv.piCongrLeft (fun _ : Fin k => Circle) index
  have hq := measurePreserving_piCongrLeft (fun _ : Fin k => (circleHaar : Measure Circle)) index
  have hp : MeasurePreserving (Prod.map e q) (backgroundMeasure depth deg) (lowerLaw k) :=
    heμ.prod hq
  have hcomm : Semiconj (Prod.map e q) (backgroundShift T) (lowerStep t) := by
    intro x
    apply Prod.ext
    · change e (x.1 + ResidueFourierSpec.allOnes depth) = e x.1 + ResidueSpec.diagonal 1
      rw [map_add, ResidueFourierSpec.allOnes, hproj]
    · have hc (i : Fin (k + 1)) :
          coefficients T x.2 0 i = Fin.snoc (α := fun _ => Circle) (q x.2) t i := by
        induction i using Fin.lastCases with
        | last => simp [coefficients, T, deg]
        | cast i =>
          simp only [coefficients, Fin.val_castSucc, i.isLt, dite_true, Fin.snoc_castSucc, deg]
          exact (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Circle)
            index x.2 ⟨0, i⟩).symm
      funext j
      change x.2 ⟨0, j⟩ * coefficients T x.2 0 j.succ =
        x.2 ⟨0, j⟩ * Fin.snoc (α := fun _ => Circle) (q x.2) t j.succ
      rw [hc]
  have hs := (CharacterOrbits.stationary depth 1 deg T).1
  let f := Lp.compMeasurePreserving (Prod.map e q) hp F
  have hf : f ≠ 0 := by
    intro h
    apply hF
    have hn := Lp.norm_compMeasurePreserving F hp
    change ‖f‖ = ‖F‖ at hn
    simpa [h] using hn.symm
  have hfe := pullback_eigen hp hs hcomm F lam he
  let lamC : Circle := ⟨lam, mem_sphere_zero_iff_norm.mpr (eigen_norm_one hs f hf hfe)⟩
  have htop : IndependentTops deg T :=
    ht.elim (fun hk => CharacterOrbits.independentTops_of_zero_degrees _ (fun _ => hk))
      (CharacterOrbits.independentTops_single k t)
  obtain ⟨v, hv, hmul, c, hc, hfc⟩ :=
    (CharacterOrbits.eigenfunctions depth 1 deg T htop f lamC hf).mp hfe
  let ψ := v.1.val.compAddMonoidHom e.symm.toAddMonoidHom
  let b := penultimateExponent v.2 0
  have hψ (z : ResidueFourierSpec.Residues depth) : ψ (e z) = v.1.val z := by
    change v.1.val (e.symm (e z)) = _
    rw [e.symm_apply_apply]
  refine ⟨ψ, v.1.prop.comp hec, b, c, ?_, hc, ?_, ?_⟩
  · intro hk
    simp [b, penultimateExponent, deg, hk]
  · change (lamC : ℂ) = _
    apply congrArg (fun z : Circle => (z : ℂ))
    rw [← hmul, ← hproj (ResidueSpec.diagonal 1), hψ]
    simp [multiplier, b, T, ResidueFourierSpec.allOnes, depth]
  · have hpen : Measurable (lowerPenultimate k) := by
      unfold lowerPenultimate
      split
      · exact measurable_pi_apply _
      · exact measurable_const
    have hψm : Measurable ψ := (v.1.prop.comp hec).measurable
    apply ae_eq_of_pull hp (Lp.aestronglyMeasurable F).aemeasurable
      ((measurable_const.mul ((measurable_subtype_coe : Measurable (fun z : Circle => (z : ℂ))).comp (hψm.comp measurable_fst))).mul
        ((measurable_subtype_coe : Measurable (fun z : Circle => (z : ℂ))).comp
          ((continuous_zpow b : Continuous (fun z : Circle => z ^ b)).measurable.comp (hpen.comp measurable_snd)))).aemeasurable
    filter_upwards [Lp.coeFn_compMeasurePreserving F hp, hfc] with x hx hx'
    change f x = F ((Prod.map e q) x) at hx
    change F ((Prod.map e q) x) = c * (ψ (e x.1) : ℂ) *
      ((lowerPenultimate k (q x.2) ^ b : Circle) : ℂ)
    rw [← hx, hx', hψ, modeFunction, Circle.coe_mul, mul_assoc]
    congr 2
    by_cases hk : 0 < k
    · let j : LowerIndex deg := ⟨0, ⟨k - 1, Nat.sub_lt hk (by decide)⟩⟩
      have hj : ∀ i : LowerIndex deg, i ≠ j → v.2 i = 0 := by
        rintro ⟨i, l⟩ hn
        have hi : i = 0 := Subsingleton.elim _ _
        subst i
        apply hv
        change l.val + 1 < k
        have hl : l.val ≠ k - 1 := fun h => hn (congrArg (Sigma.mk 0) (Fin.ext h))
        have := l.isLt
        change l.val < k at this
        omega
      rw [Finset.prod_eq_single j (fun i _ hi => by rw [hj i hi, zpow_zero])
        (fun hn => (hn (Finset.mem_univ _)).elim)]
      simp only [lowerPenultimate, dite_eq_left hk, b, penultimateExponent, deg]
      rfl
    · rw [lowerPenultimate, dite_eq_right hk, one_zpow]
      apply congrArg (fun z : Circle => (z : ℂ))
      exact Finset.prod_eq_one fun (j : LowerIndex deg) _ => (hk (Nat.zero_lt_of_lt j.2.isLt)).elim
open private residueProjection_translate from
  MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CoordinateClasses

private def lowerCoefficients (phase : PhaseModelData) (t : Circle) :
    (Fin (coordinateDegree phase) → Circle) → RawPhaseCoordinates phase :=
  match phase with
  | .haar => fun _ => ()
  | .fixed .. | .moving .. => fun A => Fin.snoc A t

private theorem read_maskedPolynomial {B : Set Nat.Primes} (a : RadialSpec.RadialLogWeights B)
    (phase : PhaseModelData) (t : Circle)
    (x : ProfiniteInt × (Fin (coordinateDegree phase) → Circle)) :
    rawBackgroundRead a phase (x.1, maskedPolynomial t x.2) =
      (rawResidueHom a phase x.1, lowerCoefficients phase t x.2) := by
  cases phase with
  | haar => rfl
  | fixed | moving =>
    refine Prod.ext rfl (funext fun j => ?_)
    exact (ComplexShiftLimits.binomialPhaseCoordinates _ _).2 j

private theorem measurable_read {B : Set Nat.Primes} (a : RadialSpec.RadialLogWeights B)
    (phase : PhaseModelData) : Measurable (rawBackgroundRead a phase) := by
  refine ((continuous_rawResidueHom a phase).measurable.comp measurable_fst).prodMk ?_
  cases phase with
  | haar => exact measurable_const
  | fixed | moving =>
    exact Measurable.of_eval fun j => (measurable_leadingDifference j.val).comp measurable_snd

private theorem read_step {B : Set Nat.Primes} (a : RadialSpec.RadialLogWeights B)
    (phase : PhaseModelData) (t : Circle)
    (x : ProfiniteInt × (Fin (coordinateDegree phase) → Circle)) :
    let P := fun y : ProfiniteInt × (Fin (coordinateDegree phase) → Circle) =>
      (y.1, maskedPolynomial t y.2)
    rawBackgroundRead a phase (P (lowerStep t x)) =
      coordinateShift (rawBackgroundRead a phase (P x)) := by
  intro P
  rw [show P (lowerStep t x) = backgroundStep (P x) from
    Prod.ext rfl ((ComplexShiftLimits.maskLowerUpdate _ t).2 x.2)]
  refine Prod.ext (residueProjection_translate a phase x.1) ?_
  cases phase with
  | haar => rfl
  | fixed | moving =>
    have hp : ShiftSpec.shift (maskedPolynomial t x.2) =
        TopCoordinatesSpec.binomialPhase (updateCoefficients (Fin.snoc x.2 t)) :=
      (funext (CoordinateClasses.coefficientShift _ _)).symm
    funext j
    change TopCoordinatesSpec.leadingDifference j.val (ShiftSpec.shift (maskedPolynomial t x.2)) =
      updateCoefficients (fun i => TopCoordinatesSpec.leadingDifference i.val
        (maskedPolynomial t x.2)) j
    rw [hp, show (fun i : Fin (_ + 1) => TopCoordinatesSpec.leadingDifference i.val
        (maskedPolynomial t x.2)) = Fin.snoc x.2 t from
          funext fun i => (ComplexShiftLimits.binomialPhaseCoordinates _ _).2 i]
    exact (ComplexShiftLimits.binomialPhaseCoordinates _ _).2 j

private theorem read_fixedFibre {B : Set Nat.Primes} (a : RadialSpec.RadialLogWeights B)
    (phase : PhaseModelData) (hr : 0 < phaseModelRootOrder phase) (t : Circle)
    (x : ProfiniteInt × (Fin (coordinateDegree phase) → Circle)) :
    InFibre (some t) (rawBackgroundRead a phase (x.1, maskedPolynomial t x.2)) := by
  intro u hu
  cases hu
  rw [read_maskedPolynomial]
  cases phase with
  | haar => exact (Nat.lt_irrefl 0 hr).elim
  | fixed | moving =>
    change some (Fin.snoc (α := fun _ => Circle) x.2 t (Fin.last _)) = some t
    rw [Fin.snoc_last]

private theorem monomial_read {B : Set Nat.Primes} {a : RadialSpec.RadialLogWeights B}
    {phase : PhaseModelData} (ω : ResidueCharacter a phase) (b : ℤ) (t : Circle)
    (x : ProfiniteInt × (Fin (coordinateDegree phase) → Circle)) :
    monomial ω b (rawBackgroundRead a phase (x.1, maskedPolynomial t x.2)) =
      ω.val (rawResidueHom a phase x.1) * lowerPenultimate _ x.2 ^ b := by
  rw [read_maskedPolynomial]
  cases phase with
  | haar | fixed => rfl
  | moving r χ w d β ρ =>
    let k := coordinateDegree (.moving r χ w d β ρ)
    change _ * (if h : 0 < k then Fin.snoc (α := fun _ => Circle) x.2 t
      ⟨k - 1, by omega⟩ else 1) ^ b =
      _ * (if h : 0 < k then x.2 ⟨k - 1, Nat.sub_lt h (by decide)⟩ else 1) ^ b
    by_cases hk : 0 < k
    · simp only [dite_eq_left hk]
      let i : Fin k := ⟨k - 1, Nat.sub_lt hk (by decide)⟩
      rw [show (⟨k - 1, by omega⟩ : Fin (k + 1)) = i.castSucc from rfl, Fin.snoc_castSucc]
    · simp only [dite_eq_right hk]

private theorem rawResidueHom_one {B : Set Nat.Primes} (a : RadialSpec.RadialLogWeights B)
    (phase : PhaseModelData) : rawResidueHom a phase (ResidueSpec.diagonal 1) = 1 := by
  refine Prod.ext rfl (funext fun p => ?_)
  change LocalUniformity.Compatible.residue _ _ ((ResidueSpec.diagonal 1) p.val) = 1
  simp [ResidueSpec.diagonal]

private theorem measurable_monomial {B : Set Nat.Primes} {a : RadialSpec.RadialLogWeights B}
    {phase : PhaseModelData} (ω : ResidueCharacter a phase) (b : ℤ) :
    Measurable (monomial ω b) := by
  refine (ω.prop.measurable.comp measurable_fst).mul ?_
  apply (continuous_zpow b : Continuous (fun z : Circle => z ^ b)).measurable.comp
  cases phase with
  | haar | fixed => exact measurable_const
  | moving =>
    simp only [penultimate]
    split
    · exact (measurable_pi_apply _).comp measurable_snd
    · exact measurable_const

private theorem rawFixedEigenfunctions {B : Set Nat.Primes} (a : RadialSpec.RadialLogWeights B)
    (phase : PhaseModelData) (t : Circle) (ht : AdmissibleTop (coordinateDegree phase) t) :
    RawEigenfunctions (rawFixedLaw a phase t) t := by
  let k := coordinateDegree phase
  let P (x : ProfiniteInt × (Fin k → Circle)) := (x.1, maskedPolynomial t x.2)
  let R := rawBackgroundRead a phase ∘ P
  have hp : MeasurePreserving P (lowerLaw k) (maskBackgroundKernel k t) :=
    ⟨measurable_fst.prodMk ((AbstractMaskSpec.measurable_maskedPolynomial k).comp
      (measurable_const.prodMk measurable_snd)), (ComplexShiftLimits.maskBackgroundKernelApply k t).symm⟩
  have hR : MeasurePreserving R (lowerLaw k) (rawFixedLaw a phase t) :=
    ((measurable_read a phase).measurePreserving _).comp hp
  have hs : MeasurePreserving (lowerStep t) (lowerLaw k) (lowerLaw k) := by
    have hm : MeasurePreserving (ResidueSpec.translate 1) residueHaar residueHaar :=
      (ResidueHaar.translationInvariant (ResidueSpec.diagonal 1)).congr
        (continuous_id.add continuous_const).measurable (ae_of_all _ fun x => add_comm _ _)
    exact hm.prod (ComplexShiftLimits.maskLowerUpdate k t).1
  have hcomm : Semiconj R (lowerStep t) coordinateShift := read_step a phase t
  have hS : MeasurePreserving coordinateShift (rawFixedLaw a phase t) (rawFixedLaw a phase t) :=
    hR.of_semiconj hs hcomm (CoordinateClasses.coordinateShiftLaws B a phase).1
  intro F lam hF
  constructor
  · intro he
    let f := Lp.compMeasurePreserving R hR F
    have hf : f ≠ 0 := by
      intro h
      apply hF
      have hn := Lp.norm_compMeasurePreserving F hR
      change ‖f‖ = ‖F‖ at hn
      simpa [h] using hn.symm
    obtain ⟨ψ, hψ, b, c, hb, hc, hlam, hfc⟩ :=
      lowerEigenfunction k t ht f lam hf (pullback_eigen hR hs hcomm F lam he)
    have he' : ∀ᵐ x ∂lowerLaw k, F (R x) = c * (ψ x.1 : ℂ) *
        (lowerPenultimate k x.2 ^ b : Circle) :=
      (Lp.coeFn_compMeasurePreserving F hR).symm.trans hfc
    have hdesc : ∀ᵐ x ∂lowerLaw k,
        F (rawResidueHom a phase x.1, lowerCoefficients phase t x.2) =
          c * (ψ x.1 : ℂ) * (lowerPenultimate k x.2 ^ b : Circle) := by
      filter_upwards [he'] with x hx
      exact (congrArg F (read_maskedPolynomial a phase t x).symm).trans hx
    obtain ⟨ω, hω⟩ := descendedCharacter_of_ae_monomial
      (Measure.pi fun _ : Fin k => (circleHaar : Measure Circle)) a phase ψ hψ c hc
      (fun A => lowerPenultimate k A ^ b) (fun z A => F (z, lowerCoefficients phase t A)) hdesc
    refine ⟨ω, b, c, hb, hc, ?_, ?_⟩
    · rw [hlam, ← hω, rawResidueHom_one]
    · apply ae_eq_of_pull hR (Lp.aestronglyMeasurable F).aemeasurable
        (measurable_const.mul ((measurable_subtype_coe : Measurable (fun z : Circle => (z : ℂ))).comp (measurable_monomial ω b))).aemeasurable
      filter_upwards [he'] with x hx
      change F (R x) = c * (monomial ω b (R x) : ℂ)
      exact hx.trans (by simp only [Function.comp_def, R, P, monomial_read, hω, Circle.coe_mul, mul_assoc, k])
  · rintro ⟨ω, b, c, hb, hc, rfl, he⟩
    apply ae_eq_of_pull hR ((Lp.aestronglyMeasurable F).aemeasurable.comp_quasiMeasurePreserving hS.quasiMeasurePreserving)
      (aemeasurable_const.mul (Lp.aestronglyMeasurable F).aemeasurable)
    have he' := hR.quasiMeasurePreserving.ae_eq_comp he
    filter_upwards [he', hs.quasiMeasurePreserving.ae_eq_comp he'] with x hx hx'
    change F (coordinateShift (R x)) = _ * F (R x)
    rw [← hcomm x]
    change F (R (lowerStep t x)) = _ * F (R x)
    have hstep : monomial ω b (coordinateShift (R x)) =
        (ω.val 1 * t ^ b) * monomial ω b (R x) :=
      monomial_step ω b t _ hb (fun h =>
        read_fixedFibre a phase (by cases phase with
          | haar => exact (Nat.lt_irrefl 0 h).elim
          | fixed => exact (Nat.lt_irrefl 0 h).elim
          | moving r χ w d β ρ => exact r.pos) t x)
    rw [show F (R (lowerStep t x)) = c * (monomial ω b (R (lowerStep t x)) : ℂ) from hx',
      hcomm x, hstep, show F (R x) = c * (monomial ω b (R x) : ℂ) from hx, Circle.coe_mul]
    change c * (_ * _) = _ * (c * _)
    ring

theorem rawEigenfunctions : rawEigenfunctionsStatement := by
  constructor
  · intro B a
    have h : rawFixedLaw a .haar 1 = rawHaarLaw a := by
      unfold rawFixedLaw rawHaarLaw
      rw [ComplexShiftLimits.maskBackgroundKernelApply, Measure.map_map (measurable_read a .haar)]
      · change (lowerLaw 0).map ((fun z => rawCoordinates a .haar z ()) ∘ Prod.fst) = _
        have hm : MeasurePreserving (Prod.fst : ProfiniteInt × (Fin 0 → Circle) → _)
            (lowerLaw 0) residueHaar := measurePreserving_fst
        rw [← Measure.map_map _ measurable_fst, hm.map_eq]
        exact ((continuous_rawResidueHom a .haar).measurable.prodMk measurable_const)
      · exact measurable_fst.prodMk ((AbstractMaskSpec.measurable_maskedPolynomial 0).comp
          (measurable_const.prodMk measurable_snd))
    rw [← h]
    exact rawFixedEigenfunctions a .haar 1 (Or.inl rfl)
  · intro B a phase t _ ht
    exact rawFixedEigenfunctions a phase t ht

open private fullField from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.RecoverPinsker
open scoped MeasureTheory

open EntropySpec

private theorem completedFactor {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (Y₀ : X → Y) (f : X → ℂ)
    (hf : Measurable[completedField μ (MeasurableSpace.comap Y₀ inferInstance)] f) :
    ∃ g : Y → ℂ, Measurable g ∧ f =ᵐ[μ] g ∘ Y₀ := by
  let m := completedField μ (MeasurableSpace.comap Y₀ inferInstance)
  have hm : StronglyMeasurable[m] f := hf.stronglyMeasurable
  clear hf
  induction f, hm using StronglyMeasurable.induction' with
  | const z => exact ⟨fun _ => z, measurable_const, Filter.EventuallyEq.rfl⟩
  | @pcw f₁ f₂ s hf₁ hf₂ hs h₁ h₂ =>
    obtain ⟨_, ⟨v, hv, rfl⟩, hvs⟩ := hs
    obtain ⟨g₁, hg₁, he₁⟩ := h₁
    obtain ⟨g₂, hg₂, he₂⟩ := h₂
    classical
    refine ⟨v.piecewise g₁ g₂, hg₁.piecewise hv hg₂, ?_⟩
    filter_upwards [hvs, he₁, he₂] with x hx h₁ h₂
    change (x ∈ s) = (Y₀ x ∈ v) at hx
    by_cases h : x ∈ s
    · simpa only [Set.piecewise_eq_of_mem s _ _ h, Function.comp_def,
        Set.piecewise_eq_of_mem v _ _ (hx ▸ h)] using h₁
    · simpa only [Set.piecewise_eq_of_notMem s _ _ h, Function.comp_def,
        Set.piecewise_eq_of_notMem v _ _ (hx ▸ h)] using h₂
  | @lim i f hi hf hh ht =>
    choose g hg he using hh
    refine ⟨fun y => Filter.limUnder Filter.atTop (fun n => g n y),
      (StronglyMeasurable.limUnder (fun n => (hg n).stronglyMeasurable)).measurable, ?_⟩
    filter_upwards [ae_all_iff.2 he] with x hx
    change f x = Filter.limUnder Filter.atTop (fun n => g n (Y₀ x))
    have hseq : (fun n => g n (Y₀ x)) = fun n => i n x := funext fun n => (hx n).symm
    rw [hseq, (ht x).limUnder_eq]

private theorem observed_of_raw {X : Type*} [MeasurableSpace X] {A : Type*} [MeasurableSpace A]
    {B : Set Nat.Primes} {a : RadialSpec.RadialLogWeights B} {phase : PhaseModelData}
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : ShiftSpec.ProcessLaw ℂ)
    (S : X → X) (X₀ : X → Path ℂ) (C : X → RawCoordinates a phase)
    (K₀ : Path (A × ℂ) → Path (ProbabilityMeasure ℂ))
    (W : X → Path (A × ℂ)) (C₀ : Path (A × ℂ) → RawCoordinates a phase)
    (u : Option Circle) (t : Circle)
    (condition : ResidueCharacter a phase → ℤ → Prop)
    (hS : MeasurePreserving S μ μ) (hX : MeasurePreserving X₀ μ (ν : Measure _))
    (hCs : ∀ᵐ x ∂μ, C (S x) = coordinateShift (C x)) (hXs : Semiconj X₀ S ShiftSpec.shift)
    (hmC : Measurable C)
    (hWC : C₀ ∘ W = C) (hWX : (fun x : Path (A × ℂ) => fun h => (x h).2) ∘ W = X₀)
    (P : ShiftSpec.ProcessLaw (A × ℂ)) (hP : MeasurePreserving W μ (P : Measure _))
    (hcl : ClassPinsker a phase P ν C₀ u) (hK : MaskPredictionSpec.Conclusions P K₀ ν)
    (hRaw : RawEigenfunctions (μ.map C) t)
    (hstep : ∀ (ω : ResidueCharacter a phase) (b : ℤ), condition ω b →
      ∀ᵐ x ∂μ, monomial ω b (coordinateShift (C x)) = (ω.val 1 * t ^ b) * monomial ω b (C x))
    (hdes : ∀ (ω : ResidueCharacter a phase) (b : ℤ), condition ω b →
      ∀ c c', InFibre u c → InFibre u c' → rawCoordinateRelation a phase c c' →
        monomial ω b c = monomial ω b c')
    (hnec : ∀ (ω : ResidueCharacter a phase) (b : ℤ), (coordinateDegree phase = 0 → b = 0) →
      ∀ (g : RawCoordinates a phase → Circle),
        (∀ c c', InFibre u c → InFibre u c' → rawCoordinateRelation a phase c c' → g c = g c') →
        monomial ω b =ᵐ[μ.map C] g → condition ω b)
    (hlift : ∀ (F : Lp ℂ 2 (ν : Measure (Path ℂ))) (lam : ℂ),
      (∀ᵐ x ∂(ν : Measure (Path ℂ)), F (ShiftSpec.shift x) = lam * F x) →
        FactorsThroughKernel μ (K₀ ∘ W) (F ∘ X₀)) :
    ObservedSpectrum μ ν X₀ C (K₀ ∘ W) t condition := by
  obtain ⟨_, htop, code, hmcode, hre, heq, hpin⟩ := hcl
  let X₁ (x : Path (A × ℂ)) : Path ℂ := fun h => (x h).2
  let P₀ : Measure (Path (A × ℂ)) := P
  have hfields : completedField P₀ (MeasurableSpace.comap (code ∘ C₀) inferInstance) =
      kernelField P₀ K₀ := by
    have hk := hK.2.2.2.2.1
    exact le_antisymm (hk.2 _ hpin.1) (hpin.2 _ hk.1)
  let hC := hmC.measurePreserving μ
  have hmeas := (CoordinateClasses.coordinateShiftLaws B a phase).1
  have hCshift : MeasurePreserving coordinateShift (μ.map C) (μ.map C) := by
    refine ⟨hmeas, ?_⟩
    have hc' : C ∘ S =ᵐ[μ] coordinateShift ∘ C := hCs
    rw [Measure.map_map hmeas hmC, Measure.map_congr hc'.symm,
      ← Measure.map_map hmC hS.measurable, hS.map_eq]
  have hXshift := hX.of_semiconj hS hXs ShiftLimits.measurable_shift
  have hmain (F : Lp ℂ 2 (ν : Measure (Path ℂ))) (lam : ℂ) (hF : F ≠ 0)
      (he : ∀ᵐ x ∂(ν : Measure (Path ℂ)), F (ShiftSpec.shift x) = lam * F x) :
      (∃ (ω : ResidueCharacter a phase) (b : ℤ) (c : ℂ), condition ω b ∧ c ≠ 0 ∧
        lam = ((ω.val 1 * t ^ b : Circle) : ℂ) ∧
        (fun x => F (X₀ x)) =ᵐ[μ] (fun x => c * (monomial ω b (C x) : ℂ))) ∧
      FactorsThroughKernel μ (K₀ ∘ W) (F ∘ X₀) := by
    have hfac := hlift F lam he
    obtain ⟨g, hgm, hg⟩ := hfac
    have hmf : Measurable[completedField P₀ (MeasurableSpace.comap (code ∘ C₀) inferInstance)]
        (g ∘ K₀) := by
      rw [hfields]
      change Measurable[observedField P₀ K₀ Set.univ] (g ∘ K₀)
      rw [fullField P₀ K₀]
      exact (hgm.comp (Measurable.of_comap_le le_rfl :
        Measurable[MeasurableSpace.comap K₀ inferInstance] K₀)).mono le_eventuallyMeasurableSpace le_rfl
    obtain ⟨w, hwm, hw⟩ := completedFactor P₀ (code ∘ C₀) _ hmf
    have hw' := hP.quasiMeasurePreserving.ae_eq_comp hw
    let G := w ∘ code
    have hGm : Measurable G := hwm.comp hmcode
    have hG : F ∘ X₀ =ᵐ[μ] G ∘ C := by
      filter_upwards [hg, hw'] with x hx hy
      exact hx.trans (hy.trans (congrArg G (congrFun hWC x)))
    have hGL : MemLp G 2 (μ.map C) :=
      (memLp_map_measure_iff hGm.stronglyMeasurable.aestronglyMeasurable hmC.aemeasurable).2
        ((Lp.memLp F).comp_measurePreserving hX |>.ae_eq hG)
    let Gₗ := hGL.toLp G
    have hGL' : (Gₗ : RawCoordinates a phase → ℂ) ∘ C =ᵐ[μ] F ∘ X₀ :=
      (hC.quasiMeasurePreserving.ae_eq_comp hGL.coeFn_toLp).trans hG.symm
    have hn : Gₗ ≠ 0 := by
      intro hz
      apply hF
      apply Lp.ext
      apply ae_eq_of_pull hX (Lp.aestronglyMeasurable F).aemeasurable (Lp.aestronglyMeasurable (0 : Lp ℂ 2 (ν : Measure (Path ℂ)))).aemeasurable
      refine hGL'.symm.trans ?_
      rw [hz]
      exact (hC.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_zero ℂ 2 (μ.map C))).trans
        (hX.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_zero ℂ 2 (ν : Measure (Path ℂ)))).symm
    have hev : ∀ᵐ x ∂μ.map C, Gₗ (coordinateShift x) = lam * Gₗ x := by
      apply ae_eq_of_pull hC ((Lp.aestronglyMeasurable Gₗ).aemeasurable.comp_quasiMeasurePreserving hCshift.quasiMeasurePreserving)
        (aemeasurable_const.mul (Lp.aestronglyMeasurable Gₗ).aemeasurable)
      filter_upwards [hGL', hS.quasiMeasurePreserving.ae hGL', hX.quasiMeasurePreserving.ae he, hCs]
        with x h₁ h₂ h₃ h₄
      change Gₗ (coordinateShift (C x)) = lam * Gₗ (C x)
      rw [← h₄, show Gₗ (C (S x)) = F (X₀ (S x)) from h₂, hXs x, h₃,
        show Gₗ (C x) = F (X₀ x) from h₁]
    obtain ⟨ω, b, c, hb, hc, hlam, hmono⟩ := (hRaw Gₗ lam hn).mp hev
    let liftCircle (z : ℂ) : Circle := if hz : ‖z‖ = 1 then ⟨z, mem_sphere_zero_iff_norm.2 hz⟩ else 1
    have hcircle (z : Circle) : liftCircle (z : ℂ) = z := by
      apply Subtype.ext
      simp [liftCircle]
    have hchar : monomial ω b =ᵐ[μ.map C] (fun x => liftCircle (G x / c)) := by
      filter_upwards [hmono, hGL.coeFn_toLp] with x hx hx'
      rw [← hx', hx, mul_comm, mul_div_cancel_right₀ _ hc, hcircle]
    have hcond := hnec ω b hb _ (fun x y hx hy hxy => congrArg
      (fun z => liftCircle (w z / c)) ((heq x y hx hy).2 hxy)) hchar
    exact ⟨⟨ω, b, c, hcond, hc, hlam,
      hGL'.symm.trans (hC.quasiMeasurePreserving.ae_eq_comp hmono)⟩, ⟨g, hgm, hg⟩⟩
  refine ⟨fun lam => ⟨?_, ?_⟩, hmain⟩
  · rintro ⟨F, hF, he⟩
    obtain ⟨⟨ω, b, c, hcnd, hc, hlam, _⟩, _⟩ := hmain F lam hF he
    exact ⟨ω, b, hcnd, hlam⟩
  · rintro ⟨ω, b, hcnd, rfl⟩
    let m (c : RawCoordinates a phase) : ℂ := monomial ω b c
    have hmb : Measurable m := (measurable_subtype_coe : Measurable (fun z : Circle => (z : ℂ))).comp (measurable_monomial ω b)
    have hm : Measurable[completedField P₀ (MeasurableSpace.comap X₁ inferInstance)]
        (m ∘ code ∘ C₀) :=
      (hmb.comp (Measurable.of_comap_le le_rfl :
        Measurable[MeasurableSpace.comap (code ∘ C₀) inferInstance] (code ∘ C₀))).mono
          (le_eventuallyMeasurableSpace.trans hpin.1.1) le_rfl
    obtain ⟨g, hgm, he⟩ := completedFactor P₀ X₁ _ hm
    have he' : (m ∘ C) =ᵐ[μ] g ∘ X₀ := by
      have h₁ := hP.quasiMeasurePreserving.ae_eq_comp he
      have h₂ := hP.quasiMeasurePreserving.ae htop
      filter_upwards [h₁, h₂] with x hx ht
      change InFibre u (C₀ (W x)) at ht
      obtain ⟨hr, ht'⟩ := hre _ ht
      have h := congrArg (fun z : Circle => (z : ℂ)) (hdes ω b hcnd _ _ ht ht' hr)
      have hxC := congrFun hWC x
      have hxX := congrFun hWX x
      exact (congrArg m hxC.symm).trans (h.trans (hx.trans (congrArg g hxX)))
    have hnorm : ∀ᵐ x ∂(ν : Measure (Path ℂ)), ‖g x‖ = 1 := by
      apply ae_eq_of_pull hX (hgm.norm.aemeasurable) measurable_const.aemeasurable
      filter_upwards [he'] with x hx
      change ‖g (X₀ x)‖ = 1
      change m (C x) = g (X₀ x) at hx
      rw [← hx]
      exact Circle.norm_coe _
    have hmem : MemLp g 2 (ν : Measure (Path ℂ)) :=
      MemLp.of_bound hgm.stronglyMeasurable.aestronglyMeasurable 1 (hnorm.mono fun _ h => h.le)
    let F := hmem.toLp g
    have hFM : (F : Path ℂ → ℂ) ∘ X₀ =ᵐ[μ] m ∘ C :=
      (hX.quasiMeasurePreserving.ae_eq_comp hmem.coeFn_toLp).trans he'.symm
    refine ⟨F, ?_, ?_⟩
    · intro hz
      have hz' : F =ᵐ[(ν : Measure (Path ℂ))] (fun _ => 0) := by rw [hz]; exact Lp.coeFn_zero ℂ 2 _
      obtain ⟨x, hx⟩ := (hnorm.and (hmem.coeFn_toLp.symm.trans hz')).exists
      rw [hx.2, norm_zero] at hx
      exact zero_ne_one hx.1
    · apply ae_eq_of_pull hX ((Lp.aestronglyMeasurable F).aemeasurable.comp_quasiMeasurePreserving hXshift.quasiMeasurePreserving)
        (aemeasurable_const.mul (Lp.aestronglyMeasurable F).aemeasurable)
      filter_upwards [hFM, hS.quasiMeasurePreserving.ae hFM, hstep ω b hcnd, hCs] with x hx hx' hs hcs
      change F (ShiftSpec.shift (X₀ x)) = _ * F (X₀ x)
      rw [← hXs x, show F (X₀ (S x)) = m (C (S x)) from hx', hcs,
        show F (X₀ x) = m (C x) from hx]
      exact congrArg (fun z : Circle => (z : ℂ)) hs


open private map_pair_eq_compProd frozenBackgroundErgodic from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LeadingErgodic
open private measurable_maskedSite measurable_scaleMasked from MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.AbstractMask
open private maskedSite_step scaleMasked_step from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MaskStationary

private theorem iidEigenfunctionToBase {D I Y : Type*}
    [MeasurableSpace D] [MeasurableSpace I] [MeasurableSpace Y]
    {μ : Measure D} [IsProbabilityMeasure μ] {ι : Measure I} [IsProbabilityMeasure ι]
    {ν : Measure Y} {η : Measure (D × Y)}
    {S : D → D} {T : Y → Y} {f : D × Path I → Y}
    (hS : MeasurePreserving S μ μ)
    (hJ : MeasurePreserving (fun x : D × Path I => (x.1, f x))
      (IidErgodicProduct.Specs.law μ ι) η)
    (hf : MeasurePreserving (Prod.snd : D × Y → Y) η ν)
    (heq : Semiconj f (IidErgodicProduct.Specs.shift S) T)
    (F : Lp ℂ 2 ν) (lam : ℂ)
    (he : ∀ᵐ x ∂ν, F (T x) = lam * F x) :
    ∃ g : Lp ℂ 2 μ, (F ∘ Prod.snd : D × Y → ℂ) =ᵐ[η] g ∘ Prod.fst := by
  have h := IidErgodicProduct.preserves (ν := ι) hS
  let hf' := hf.comp hJ
  have hfe := pullback_eigen hf' h heq F lam he
  let b := Lp.compMeasurePreserving f hf' F
  have hb : MeanProjection.Specs.koopmanValue h b = lam • b := by
    have hb' : (fun x => b (IidErgodicProduct.Specs.shift S x)) =ᵐ[_] fun x => lam * b x := hfe
    exact Lp.ext ((Lp.coeFn_compMeasurePreserving b h).trans (hb'.trans (Lp.coeFn_smul lam b).symm))
  obtain ⟨g, _, hg⟩ := (IidErgodicProduct.eigenfunctions hS h lam b).1 hb
  refine ⟨g, ae_eq_of_pull hJ
    ((Lp.aestronglyMeasurable F).aemeasurable.comp_quasiMeasurePreserving hf.quasiMeasurePreserving) ?_
    ((Lp.coeFn_compMeasurePreserving F hf').symm.trans hg)⟩
  have hfst : MeasurePreserving (Prod.fst : D × Y → D) η μ := by
    refine ⟨measurable_fst, ?_⟩
    rw [← hJ.map_eq, Measure.map_map measurable_fst hJ.measurable]
    exact (measurePreserving_fst : MeasurePreserving (Prod.fst : D × Path I → D)
      (IidErgodicProduct.Specs.law μ ι) μ).map_eq
  exact (Lp.aestronglyMeasurable g).aemeasurable.comp_quasiMeasurePreserving hfst.quasiMeasurePreserving

private theorem frozenEigenThroughKernel (M : ResidueMask) (r : ℕ+) (ρ : MaskNoise)
    (k : ℕ) (t : Circle) (ht : AdmissibleTop k t)
    (F : Lp ℂ 2 (frozenMaskLaw M r ρ k t : Measure (Path ℂ))) (lam : ℂ)
    (he : ∀ᵐ x ∂(frozenMaskLaw M r ρ k t : Measure (Path ℂ)),
      F (ShiftSpec.shift x) = lam * F x) :
    FactorsThroughKernel (frozenMaskJointKernel M r ρ k t)
      (MaskPredictionSpec.rootedK M r ρ ∘ MaskPredictionSpec.rootedPath)
      (F ∘ Prod.snd) := by
  let ν := maskInnovation r ρ
  let f (x : MaskBackground × Path (Circle × Circle)) : Path ℂ :=
    fun i => maskedSite M r i x.1 (x.2 i).1 (x.2 i).2
  have hf : Measurable f := Measurable.of_eval fun h =>
    (measurable_maskedSite M r h).comp
      (measurable_fst.prodMk ((measurable_pi_apply h).comp measurable_snd))
  have hJ : MeasurePreserving (fun x => (x.1, f x))
      (IidErgodicProduct.Specs.law (maskBackgroundKernel k t) (ν : Measure _))
      (frozenMaskJointKernel M r ρ k t) := by
    refine ⟨measurable_fst.prodMk hf, ?_⟩
    rw [(maskDisintegration M r ρ k).1 t |>.1]
    exact map_pair_eq_compProd (maskBackgroundKernel k t) (ShiftLimits.ProcessSpec.iid ν) hf
  have hX : MeasurePreserving (Prod.snd : MaskBackground × Path ℂ → Path ℂ)
      (frozenMaskJointKernel M r ρ k t) (frozenMaskLaw M r ρ k t : Measure (Path ℂ)) :=
    ⟨measurable_snd, congrArg (fun κ : Kernel Circle (Path ℂ) => κ t)
      (frozenMaskJointKernel_snd M r ρ k)⟩
  obtain ⟨g, hg⟩ := iidEigenfunctionToBase (frozenBackgroundErgodic k t ht).1 hJ hX (T := ShiftSpec.shift)
    (fun x => funext fun i => maskedSite_step M r i x.1 (x.2 (i + 1)).1 (x.2 (i + 1)).2)
    F lam he
  exact frozenFactorsThroughKernel M r ρ k t (Lp.aestronglyMeasurable F).aemeasurable hg

private theorem haarEigenThroughKernel (M : ResidueMask)
    (F : Lp ℂ 2 (haarMaskLaw M : Measure (Path ℂ))) (lam : ℂ)
    (he : ∀ᵐ x ∂(haarMaskLaw M : Measure (Path ℂ)), F (ShiftSpec.shift x) = lam * F x) :
    FactorsThroughKernel (haarMaskJointLaw M : Measure (ProfiniteInt × Path ℂ))
      (MaskPredictionSpec.haarK M ∘ MaskPredictionSpec.haarPath) (F ∘ Prod.snd) := by
  let f (x : ProfiniteInt × Path Circle) : Path ℂ := fun h => scaleMasked M h x.1 (x.2 h)
  have hf : Measurable f := Measurable.of_eval fun h =>
    (measurable_scaleMasked M h).comp
      (measurable_fst.prodMk ((measurable_pi_apply h).comp measurable_snd))
  have hJ : MeasurePreserving (fun x => (x.1, f x))
      (IidErgodicProduct.Specs.law residueHaar (circleHaar : Measure Circle))
      (haarMaskJointLaw M : Measure (ProfiniteInt × Path ℂ)) :=
    ⟨measurable_fst.prodMk hf, map_pair_eq_compProd residueHaar (ShiftLimits.ProcessSpec.iid circleHaar) hf⟩
  have hX : MeasurePreserving (Prod.snd : ProfiniteInt × Path ℂ → Path ℂ)
      (haarMaskJointLaw M : Measure _) (haarMaskLaw M : Measure (Path ℂ)) :=
    ⟨measurable_snd, haarMaskJointLaw_observed M⟩
  obtain ⟨g, hg⟩ := iidEigenfunctionToBase LeadingErgodic.residueErgodic.1 hJ hX (T := ShiftSpec.shift)
    (fun x => funext fun i => scaleMasked_step M i x.1 (x.2 (i + 1))) F lam he
  exact haarFactorsThroughKernel M (Lp.aestronglyMeasurable F).aemeasurable hg


open private measurableRootedPath measurableHaarPath haarClass rootedClass
  rootedParameters polynomialFromCoordinates from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PinskerCoordinates
open private translate_zero from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MaskPrediction

private theorem haarRawLaw_eq {B : Set Nat.Primes} (a : RadialSpec.RadialLogWeights B)
    (M : ResidueMask) :
    (haarMaskJointLaw M : Measure (ProfiniteInt × Path ℂ)).map
      (fun x => rawCoordinates a .haar x.1 ()) = rawHaarLaw a := by
  have hR : Measurable (fun z : ProfiniteInt => rawCoordinates a .haar z ()) :=
    (continuous_rawResidueHom a .haar).measurable.prodMk measurable_const
  change _ = residueHaar.map _
  rw [show (fun x : ProfiniteInt × Path ℂ => rawCoordinates a .haar x.1 ()) =
    (fun z => rawCoordinates a .haar z ()) ∘ Prod.fst from rfl, ← Measure.map_map hR measurable_fst]
  congr 1
  exact Measure.fst_compProd residueHaar (haarMaskPathKernel M)

theorem haarSpectrum : haarSpectrumStatement := by
  intro B a ℓ M hA hM
  let μ := haarMaskJointLaw M
  let C (x : ProfiniteInt × Path ℂ) := rawCoordinates a .haar x.1 ()
  let W := MaskPredictionSpec.haarPath
  let ν := haarMaskLaw M
  have hCread : haarCoordinates a ∘ W = C := by
    funext x
    change rawCoordinates a .haar (ResidueSpec.translate 0 x.1) () = _
    have h0 : ResidueSpec.translate 0 x.1 = x.1 := translate_zero _
    rw [h0]
  have hmC : Measurable C := ((continuous_rawResidueHom a .haar).measurable.comp measurable_fst).prodMk
    measurable_const
  have hCs : Semiconj C haarJointStep coordinateShift :=
    fun x => Prod.ext (residueProjection_translate a .haar x.1) rfl
  have hRaw : RawEigenfunctions ((μ : Measure _).map C) 1 := by
    rw [haarRawLaw_eq a M]
    exact rawEigenfunctions.1 B a
  have hX : MeasurePreserving (Prod.snd : ProfiniteInt × Path ℂ → Path ℂ)
      (μ : Measure _) (ν : Measure _) := ⟨measurable_snd, haarMaskJointLaw_observed M⟩
  exact observed_of_raw (μ : Measure _) ν haarJointStep Prod.snd C (MaskPredictionSpec.haarK M)
    W (haarCoordinates a) none 1 (fun _ b => b = 0)
    (ComplexShiftLimits.haarMaskStationary M).1
    hX (ae_of_all _ hCs) (fun _ => rfl)
    hmC
    hCread rfl (μ.map W) (measurableHaarPath.measurePreserving _)
    (haarClass a ℓ M hA.1 hM) (MaskPrediction.haar M).1 hRaw
    (fun ω b hb => ae_of_all _ fun x => monomial_step ω b 1 (C x) (fun _ => hb)
      (fun h => (Nat.lt_irrefl 0 h).elim))
    (fun ω b hb x y hx hy hr => congrArg (monomial ω b) (show x = y from hr))
    (fun _ _ hb _ _ _ => hb rfl) (haarEigenThroughKernel M)

private theorem fixedRawLaw_eq {B : Set Nat.Primes} (a : RadialSpec.RadialLogWeights B)
    (phase : PhaseModelData) (M : ResidueMask) (r : ℕ+) (ρ : MaskNoise) (t : Circle) :
    let k := coordinateDegree phase
    (frozenMaskJointKernel M r ρ k t).map (rawBackgroundRead a phase ∘ Prod.fst) =
      rawFixedLaw a phase t := by
  intro k
  rw [← Measure.map_map (measurable_read a phase) measurable_fst]
  unfold rawFixedLaw
  congr 1
  rw [(maskDisintegration M r ρ k).1 t |>.1]
  exact Measure.fst_compProd _ _

private theorem read_backgroundStep {B : Set Nat.Primes} (a : RadialSpec.RadialLogWeights B)
    (phase : PhaseModelData) (x : MaskBackground)
    (hp : TopCoordinatesSpec.IsPhasePolynomial (coordinateDegree phase) x.2) :
    rawBackgroundRead a phase (backgroundStep x) =
      coordinateShift (rawBackgroundRead a phase x) := by
  refine Prod.ext (residueProjection_translate a phase x.1) ?_
  cases phase with
  | haar => rfl
  | fixed | moving =>
    obtain ⟨A, hA, _⟩ := (ComplexShiftLimits.phasePolynomialExpansion _ _).1 hp
    have hcoeff : (fun j => TopCoordinatesSpec.leadingDifference j.val
          (TopCoordinatesSpec.binomialPhase A)) = A :=
      funext (ComplexShiftLimits.binomialPhaseCoordinates _ A).2
    have hshift := funext (CoordinateClasses.coefficientShift _ A)
    change (fun j => TopCoordinatesSpec.leadingDifference j.val (ShiftSpec.shift x.2)) =
      updateCoefficients (fun j => TopCoordinatesSpec.leadingDifference j.val x.2)
    rw [hA, show ShiftSpec.shift (TopCoordinatesSpec.binomialPhase A) = _ from hshift.symm, hcoeff]
    exact funext (ComplexShiftLimits.binomialPhaseCoordinates _ _).2

open private frozenPolynomial from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PinskerCoordinates

open private measurableInFibre from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PinskerCoordinates

private theorem rootedSpectrum_of_class {B : Set Nat.Primes}
    (a : RadialSpec.RadialLogWeights B) (phase : PhaseModelData)
    (hr : 0 < phaseModelRootOrder phase) (M : ResidueMask) (r : ℕ+) (ρ : MaskNoise)
    (hclass : ∀ t : Circle,
      let k := coordinateDegree phase
      let J : ProbabilityMeasure (MaskBackground × Path ℂ) :=
        ⟨frozenMaskJointKernel M r ρ k t, inferInstance⟩
      ClassPinsker a phase (J.map MaskPredictionSpec.rootedPath) (frozenMaskLaw M r ρ k t)
        (rootedCoordinates a phase) (some t)) :
    RootedSpectrum a phase M r ρ := by
  intro t ht
  let k := coordinateDegree phase
  let μ := frozenMaskJointKernel M r ρ k t
  let J : ProbabilityMeasure (MaskBackground × Path ℂ) := ⟨μ, inferInstance⟩
  let C : MaskBackground × Path ℂ → RawCoordinates a phase := rawBackgroundRead a phase ∘ Prod.fst
  let W := MaskPredictionSpec.rootedPath
  let ν := frozenMaskLaw M r ρ k t
  have hWC : rootedCoordinates a phase ∘ W = C := by
    funext x
    change rawCoordinates a phase (ResidueSpec.translate 0 x.1.1) (rawPhaseProjection phase x.1.2) = _
    have h0 : ResidueSpec.translate 0 x.1.1 = x.1.1 := translate_zero _
    rw [h0]
    rfl
  have hMP : MeasurePreserving W μ (J.map W : Measure _) := measurableRootedPath.measurePreserving _
  have hfib : ∀ᵐ x ∂μ, InFibre (some t) (C x) := by
    filter_upwards [hMP.quasiMeasurePreserving.ae (hclass t).2.1] with x hx
    exact congrFun hWC x ▸ hx
  have hC : MeasurePreserving C μ (rawFixedLaw a phase t) :=
    ⟨(measurable_read a phase).comp measurable_fst, fixedRawLaw_eq a phase M r ρ t⟩
  have hRaw : RawEigenfunctions (μ.map C) t := hC.map_eq.symm ▸ rawEigenfunctions.2 B a phase t hr ht
  have hXs : MeasurePreserving (Prod.snd : MaskBackground × Path ℂ → Path ℂ) μ (ν : Measure _) :=
    ⟨measurable_snd, congrArg (fun κ : Kernel Circle (Path ℂ) => κ t)
      (frozenMaskJointKernel_snd M r ρ k)⟩
  refine observed_of_raw μ ν jointStep Prod.snd C (MaskPredictionSpec.rootedK M r ρ)
    W (rootedCoordinates a phase) (some t) t phaseCondition
    (ComplexShiftLimits.frozenMaskStationary M r ρ k t).1 hXs ?_ (fun _ => rfl)
    hC.measurable hWC rfl (J.map W) hMP (hclass t)
    (MaskPrediction.frozen M r ρ k t).1 hRaw ?_ ?_ ?_ (frozenEigenThroughKernel M r ρ k t ht)
  · filter_upwards [frozenPolynomial M r ρ k t] with x hx
    exact read_backgroundStep a phase x.1 hx
  · intro ω b hc
    filter_upwards [hfib] with x hx
    exact monomial_step ω b t (C x)
      (fun hz => by simpa [phaseCondition, hz] using hc) (fun _ => hx)
  · intro ω b hc c c' h₁ h₂ hcc
    by_cases hk : 0 < coordinateDegree phase
    · exact (classDescent B a phase ⟨coordinateDegree phase, hk⟩ t ω b rfl hr).1
        (by simpa [phaseCondition, hk] using hc) c c' h₁ h₂ hcc
    · have h := fixedZeroCoordinates B a phase (Nat.eq_zero_of_not_pos hk) c c'
        ((h₁ t rfl).trans (h₂ t rfl).symm) hcc
      exact congrArg (monomial ω b) h
  · intro ω b hb g hg hmono
    unfold phaseCondition
    split
    next hk =>
      have hμ : IsProbabilityMeasure (rawFixedLaw a phase t) := by
        constructor
        rw [← hC.map_eq, Measure.map_apply hC.measurable MeasurableSet.univ, Set.preimage_univ,
          measure_univ]
      have ht' : ∀ᵐ x ∂rawFixedLaw a phase t, InFibre (some t) x := by
        rw [← hC.map_eq]
        exact (ae_map_iff hC.measurable.aemeasurable
          (measurableInFibre a phase (some t))).2 hfib
      exact allowed_of_ae_classFunction a phase ⟨coordinateDegree phase, hk⟩ t ω b rfl hr ht' hg
        (hC.map_eq ▸ hmono)
    next hk => exact hb (Nat.eq_zero_of_not_pos hk)


theorem rootedSpectrum : rootedSpectrumStatement := by
  intro B a ℓ phase hA
  have hob := CoordinateClasses.coordinateObservation B a ℓ phase hA.1
  cases phase with
  | haar => trivial
  | fixed r χ w f η =>
    intro M ρ hM hρ
    have hF := hob hA.2.1 hA.2.2.2 M ρ hM hρ
    exact rootedSpectrum_of_class a (.fixed r χ w f η) r.pos M r ρ
      (fun t => rootedClass a ℓ (.fixed r χ w f η) χ w rfl M r ρ circleHaar (some t)
        hA.1 hA.2.1 hA.2.2.2 hM hF)
  | moving r χ w d β ρ =>
    intro M σ hM hσ
    have hF := hob hA.2.1.1 hA.2.2.2 M σ hM hσ
    exact rootedSpectrum_of_class a (.moving r χ w d β ρ) r.pos M r σ
      (fun t => rootedClass a ℓ (.moving r χ w d β ρ) χ w rfl M r σ circleHaar (some t)
        hA.1 hA.2.1.1 hA.2.2.2 hM hF)


/-- Each retained residue character has finite image of bounded exponent. -/
theorem residueCharacterOrder {B : Set Nat.Primes} (a : RadialSpec.RadialLogWeights B)
    (phase : PhaseModelData) (ω : ResidueCharacter a phase) :
    ∃ n : ℕ, 0 < n ∧ ∀ z, ω.val z ^ n = 1 := by
  let d : ResidueFourierSpec.Depth := fun _ => none
  obtain ⟨e, he, _, _, _⟩ := ResidueFourier.profiniteModel
  let ψ : ResidueFourierSpec.Character d :=
    ⟨ω.val.compAddMonoidHom ((rawResidueHom a phase).comp e.toAddMonoidHom),
      ω.prop.comp ((continuous_rawResidueHom a phase).comp he)⟩
  obtain ⟨n, hn, h⟩ := ResidueFourier.characterOrder d ψ
  refine ⟨n, hn, fun z => ?_⟩
  obtain ⟨y, rfl⟩ := rawResidueHom_surjective a phase z
  obtain ⟨x, rfl⟩ := e.surjective y
  exact h x

/-- A positive-degree frozen component with nontorsion top has a nontorsion
eigenvalue of its observed shift. -/
theorem rootedInfiniteOrderEigenvalue {B : Set Nat.Primes} {a : RadialSpec.RadialLogWeights B}
    {phase : PhaseModelData} {M : ResidueMask} {r : ℕ+} {ρ : MaskNoise}
    (h : RootedSpectrum a phase M r ρ) (t : Circle)
    (hk : 0 < coordinateDegree phase) (ht : ¬ IsOfFinOrder t) :
    ∃ z : Circle, ¬ IsOfFinOrder z ∧ SpectralDataSpec.IsShiftEigenvalue
      (frozenMaskLaw M r ρ (coordinateDegree phase) t : Measure (Path ℂ)) (z : ℂ) := by
  obtain ⟨b, ω, _, hb, hz⟩ :=
    infiniteOrderMultiplier B a phase ⟨coordinateDegree phase, hk⟩ t ht
  exact ⟨ω.val 1 * t ^ b, hz, ((h t (Or.inr ht)).1 _).2
    ⟨ω, b, by simpa [phaseCondition, hk] using hb, rfl⟩⟩

end
end ComplexShiftLimits.FixedEigenvalues

import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.NormalizePower
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PowerLift
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ObservablePowers
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PrimitiveParts
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LocalSeries
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ZeroBackground
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PhaseModel
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PartitionLaw
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.StepApproximation
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Batteries.Tactic.OpenPrivate

open MeasureTheory ProbabilityTheory
open ShiftLimits.StructureSpec ShiftLimits.MomentsSpec

namespace ComplexShiftLimits

open NormalizePowerSpec NoiseSpec PowerLiftSpec

noncomputable section

open private processMoment_powerLaw from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PowerLift

private theorem rootsFiniteCard (m : Positive) :
    let s : Set Circle := {z | z ^ (m : ℕ) = 1}
    s.Finite ∧ s.ncard = (m : ℕ) := by
  obtain ⟨e, he, hr, _⟩ := NoiseSymmetry.uniformRootFiber m 1
  rw [← hr]
  exact ⟨Set.finite_range e, by rw [← Nat.card_coe_set_eq,
    Nat.card_congr (Equiv.ofInjective e he).symm]; simp⟩

private theorem annihilatorOfMultiples (ρ : ProbabilityMeasure Circle) (n : ℕ)
    (h : NoiseSymmetrySpec.fourierSupportGroup ρ = AddSubgroup.zmultiples (n : ℤ)) :
    NoiseSpec.stabilizer ρ = {z | z ^ n = 1} := by
  rw [NoiseSymmetry.stabilizer_eq_annihilator ρ, h]
  ext v
  change (∀ a ∈ AddSubgroup.zmultiples (n : ℤ), v ^ a = 1) ↔ v ^ n = 1
  constructor
  · intro hv
    simpa only [zpow_natCast] using hv n (Int.mem_zmultiples_iff.mpr dvd_rfl)
  · intro hv a ha
    obtain ⟨k, rfl⟩ := Int.mem_zmultiples_iff.mp ha
    rw [zpow_mul, zpow_natCast, hv, one_zpow]

theorem finiteNoiseStabilizer : finiteNoiseStabilizerStatement := by
  intro ρ
  obtain ⟨d, hd⟩ := AddSubgroup.exists_zmultiples_eq_of_zmultiples_eq_top
    Int.zmultiples_one (NoiseSymmetrySpec.fourierSupportGroup ρ)
  rw [zsmul_eq_mul, mul_one] at hd
  have h := annihilatorOfMultiples ρ d.natAbs ((Int.zmultiples_natAbs d).trans hd).symm
  by_cases h0 : d.natAbs = 0
  · exact Or.inl (by simp [h, h0])
  · let m : Positive := ⟨d.natAbs, Nat.pos_of_ne_zero h0⟩
    exact Or.inr ⟨m, h, by rw [h]; exact rootsFiniteCard m⟩

private theorem rootsNeUniv (m : Positive) :
    {z : Circle | z ^ (m : ℕ) = 1} ≠ Set.univ := by
  intro h
  let z := Circle.exp (Real.pi / (m : ℝ))
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast m.ne_zero
  have hz : z ^ (m : ℕ) = 1 := Set.eq_univ_iff_forall.mp h z
  change (Circle.exp _) ^ (m : ℕ) = 1 at hz
  rw [← Circle.exp_natCast_mul, mul_div_cancel₀ _ hm] at hz
  have hz' := congrArg (fun v : Circle => (v : ℂ)) hz
  rw [Circle.coe_exp, Complex.exp_pi_mul_I, Circle.coe_one] at hz'
  exact (by norm_num : (-1 : ℂ) ≠ 1) hz'

private theorem supportGroupOfRepresentation {Y A : ProcessLaw Circle}
    {ρ : ProbabilityMeasure Circle} (hY : IsNoiseRepresentation Y A ρ) :
    NoiseSymmetrySpec.fourierSupportGroup ρ = AddSubgroup.zmultiples (PowerIndexSpec.powerIndex Y : ℤ) := by
  rw [← powerIndex_generates]
  apply le_antisymm
  · apply (AddSubgroup.closure_le _).mpr
    intro a ha
    by_cases h : a = 0
    · exact h ▸ AddSubgroup.zero_mem _
    · exact AddSubgroup.subset_closure ((observableExponents hY a h).mpr ha)
  · apply (AddSubgroup.closure_le _).mpr
    intro a ha
    exact AddSubgroup.subset_closure ((observableExponents hY a ha.1).mp ha)

private theorem supportOfLift (b : Positive) (Y : ProcessLaw Circle) :
    momentExponents (liftProcessLaw b Y) =
      (fun a : ℤ => (b : ℤ) * a) '' momentExponents Y := by
  classical
  have hb : (b : ℤ) ≠ 0 := by exact_mod_cast b.ne_zero
  ext k
  constructor
  · rintro ⟨hk, H, a, i, hi, rfl, hm⟩
    rw [NoiseSymmetry.processMoment_liftProcessLaw] at hm
    split_ifs at hm with h
    · have he : (b : ℤ) * (a i / (b : ℤ)) = a i := by
        rw [mul_comm, Int.ediv_mul_cancel (h i hi)]
      exact ⟨_, ⟨fun hz => hk (by rw [← he, hz, mul_zero]), H, _, i, hi, rfl, hm⟩, he⟩
    · exact (hm rfl).elim
  · rintro ⟨a, ⟨ha, H, c, i, hi, rfl, hm⟩, rfl⟩
    refine ⟨mul_ne_zero hb ha, H, fun j => (b : ℤ) * c j, i, hi, rfl, ?_⟩
    rw [NoiseSymmetry.processMoment_liftProcessLaw, ite_eq_left (fun j _ => dvd_mul_right _ _)]
    simpa only [mul_comm (b : ℤ), Int.mul_ediv_cancel _ hb] using hm

private theorem indexOfLift (b : Positive) (Y : ProcessLaw Circle) :
    PowerIndexSpec.powerIndex (liftProcessLaw b Y) = (b : ℕ) * PowerIndexSpec.powerIndex Y := by
  let f : ℤ →+ ℤ := { toFun := fun a => (b : ℤ) * a, map_zero' := mul_zero _, map_add' := mul_add _ }
  have h := powerIndex_generates (liftProcessLaw b Y)
  rw [supportOfLift] at h
  change AddSubgroup.closure (f '' momentExponents Y) = _ at h
  rw [← f.map_closure, powerIndex_generates, f.map_zmultiples] at h
  change AddSubgroup.zmultiples ((b : ℤ) * (PowerIndexSpec.powerIndex Y : ℤ)) =
    AddSubgroup.zmultiples (PowerIndexSpec.powerIndex (liftProcessLaw b Y) : ℤ) at h
  rw [← Int.natCast_mul] at h
  let u := (b : ℕ) * PowerIndexSpec.powerIndex Y
  let v := PowerIndexSpec.powerIndex (liftProcessLaw b Y)
  change AddSubgroup.zmultiples (u : ℤ) = AddSubgroup.zmultiples (v : ℤ) at h
  have hu : (u : ℤ) ∈ AddSubgroup.zmultiples (u : ℤ) := Int.mem_zmultiples_iff.mpr dvd_rfl
  have hv : (v : ℤ) ∈ AddSubgroup.zmultiples (v : ℤ) := Int.mem_zmultiples_iff.mpr dvd_rfl
  rw [h] at hu
  rw [← h] at hv
  exact Nat.dvd_antisymm (Int.natCast_dvd_natCast.mp (Int.mem_zmultiples_iff.mp hu))
    (Int.natCast_dvd_natCast.mp (Int.mem_zmultiples_iff.mp hv))

private theorem stabilizerAfterPower (m : Positive) (ρ : ProbabilityMeasure Circle)
    (h : NoiseSpec.stabilizer ρ = {z | z ^ (m : ℕ) = 1})
    (hG : NoiseSymmetrySpec.fourierSupportGroup ρ = AddSubgroup.zmultiples (m : ℤ)) :
    NoiseSpec.stabilizer (ρ.map (fun z => z ^ (m : ℕ))) = {1} := by
  let ρ' := ρ.map (fun z => z ^ (m : ℕ))
  have hmoment (k : ℤ) : fourierMoment ρ' k = fourierMoment ρ ((m : ℤ) * k) := by
    unfold fourierMoment
    change (∫ z, (z : ℂ) ^ k ∂(ρ.map (fun z : Circle => z ^ (m : ℕ))).toMeasure) = _
    have hm : Measurable (fun z : Circle => z ^ (m : ℕ)) := (continuous_id.pow _).measurable
    have hk : Continuous (fun z : Circle => (z : ℂ) ^ k) := by
      simp only [← Circle.coe_zpow]
      exact continuous_subtype_val.comp (continuous_id.zpow k)
    rw [ProbabilityMeasure.toMeasure_map, integral_map hm.aemeasurable hk.aestronglyMeasurable]
    congr 1
    funext z
    rw [Circle.coe_pow, zpow_mul, zpow_natCast]
  change NoiseSpec.stabilizer ρ' = {1}
  rw [NoiseSymmetry.stabilizer_eq_annihilator ρ']
  ext v
  change (∀ k ∈ NoiseSymmetrySpec.fourierSupportGroup ρ', v ^ k = 1) ↔ v = 1
  constructor
  · intro hv
    obtain ⟨t, ht⟩ := Circle.exp_surjective v
    let u := Circle.exp (t / (m : ℝ))
    have hm : (m : ℝ) ≠ 0 := by exact_mod_cast m.ne_zero
    have hu : u ^ (m : ℕ) = v := by
      rw [← Circle.exp_natCast_mul, mul_div_cancel₀ _ hm, ht]
    have hs : u ∈ NoiseSpec.stabilizer ρ := by
      rw [NoiseSymmetry.stabilizer_eq_annihilator]
      let K : AddSubgroup ℤ :=
        { carrier := {a | u ^ a = 1}
          zero_mem' := zpow_zero u
          add_mem' := fun {a b} ha hb => by
            change u ^ (a + b) = 1
            rw [zpow_add, show u ^ a = 1 from ha, show u ^ b = 1 from hb, mul_one]
          neg_mem' := fun {a} ha => by
            change u ^ (-a) = 1
            rw [zpow_neg, show u ^ a = 1 from ha, inv_one] }
      suffices NoiseSymmetrySpec.fourierSupportGroup ρ ≤ K from this
      apply (AddSubgroup.closure_le K).mpr
      intro a ha
      have ha' : a ∈ NoiseSymmetrySpec.fourierSupportGroup ρ := AddSubgroup.subset_closure ha
      obtain ⟨k, rfl⟩ := Int.mem_zmultiples_iff.mp (hG ▸ ha')
      change u ^ ((m : ℤ) * k) = 1
      rw [zpow_mul, zpow_natCast, hu]
      apply hv k
      apply AddSubgroup.subset_closure
      change NoiseSpec.fourierMoment ρ' k ≠ 0
      rw [show NoiseSpec.fourierMoment ρ' k = NoiseSpec.fourierMoment ρ ((m : ℤ) * k) from hmoment k]
      exact ha
    rw [h] at hs
    exact hu.symm.trans hs
  · rintro rfl
    simp

private theorem powerOfLift (b m : Positive) (Y : ProcessLaw Circle) :
    powerLaw ((m * b : Positive) : ℕ) (liftProcessLaw b Y) = powerLaw (m : ℕ) Y := by
  apply (FourierTests.processLaw_eq_iff_moments _ _).mpr
  intro H a
  rw [processMoment_powerLaw, processMoment_powerLaw, NoiseSymmetry.processMoment_liftProcessLaw]
  have he (i : ℤ) : (((m * b : Positive) : ℕ) : ℤ) * a i = ((m : ℤ) * a i) * (b : ℤ) := by
    push_cast
    ring
  simp only [he, dvd_mul_left, implies_true, ite_true,
    Int.mul_ediv_cancel _ (by exact_mod_cast b.ne_zero : (b : ℤ) ≠ 0)]

theorem normalizeNoiseLift : normalizeNoiseLiftStatement := by
  intro b m Y A ρ hY h
  have hG := supportGroupOfRepresentation hY
  have hYindex : PowerIndexSpec.powerIndex Y = (m : ℕ) := by
    have he := annihilatorOfMultiples ρ _ hG
    by_cases hp : PowerIndexSpec.powerIndex Y = 0
    · have hu : NoiseSpec.stabilizer ρ = Set.univ := by simpa [hp] using he
      exact (rootsNeUniv m (h.symm.trans hu)).elim
    · let n : Positive := ⟨PowerIndexSpec.powerIndex Y, Nat.pos_of_ne_zero hp⟩
      have hn : (NoiseSpec.stabilizer ρ).ncard = (n : ℕ) := by
        rw [he]
        exact (rootsFiniteCard n).2
      have hm : (NoiseSpec.stabilizer ρ).ncard = (m : ℕ) := by
        rw [h]
        exact (rootsFiniteCard m).2
      exact hn.symm.trans hm
  have hx := indexOfLift b Y
  rw [hYindex, mul_comm] at hx
  obtain ⟨hi, hl⟩ := PowerLift.liftAtPowerIndex (liftProcessLaw b Y) (m * b) hx.symm
  rw [powerOfLift] at hi hl
  exact ⟨stabilizerAfterPower m ρ h (hYindex ▸ hG), hi, hl, hx⟩

theorem fullNoiseLift : fullNoiseLiftStatement := by
  intro b Y A ρ hY h
  have hG := supportGroupOfRepresentation hY
  have hYindex : PowerIndexSpec.powerIndex Y = 0 := by
    by_contra hp
    let n : Positive := ⟨PowerIndexSpec.powerIndex Y, Nat.pos_of_ne_zero hp⟩
    have he := annihilatorOfMultiples ρ _ hG
    exact rootsNeUniv n (he.symm.trans h)
  exact (PowerLift.indexZeroIidHaar _).mp (by rw [indexOfLift, hYindex, mul_zero])

section Arithmetic

open ResidueSpec PrimitivePartsSpec
open scoped Topology BigOperators

private theorem angleOfExpAbs (x : ℝ) :
    |Complex.arg (Circle.exp x : ℂ)| ≤ |x| := by
  by_cases hx : |x| < Real.pi
  · rw [Circle.arg_exp (neg_lt_of_abs_lt hx) (lt_of_abs_lt hx).le]
  · exact (Complex.abs_arg_le_pi _).trans (le_of_not_gt hx)

private theorem primeAnglePower (χ : ModelCharacter) (w : Phase) (m : Positive) :
    letI : NeZero (χ.level : ℕ) := ⟨χ.level.ne_zero⟩
    let ξ := primitiveModel (χ.character ^ (m : ℕ))
    let w' := (ResidueSpec.characterStar χ * w) ^ (m : ℕ) / ResidueSpec.characterStar ξ
    ∀ p : Nat.Primes, ¬ p.val ∣ (χ.level : ℕ) →
      w' p.val = Circle.exp ((m : ℝ) * ResidueSpec.principalAngle w p) := by
  intro ξ w' p hp
  have hχ := PrimitiveParts.primitiveExtensionAgreement (χ.character ^ (m : ℕ)) p.property hp
  have he : ResidueSpec.characterStar ξ p.val = ResidueSpec.characterStar χ p.val ^ (m : ℕ) := by
    rw [← hχ, ← PrimitiveParts.completeModelCharacter χ]
    apply Subtype.ext
    rw [Circle.coe_pow, (PrimitiveParts.completeCharacterPrime _ p.property).1 hp,
      (PrimitiveParts.completeCharacterPrime _ p.property).1 hp]
    exact MulChar.pow_apply' χ.character m.ne_zero _
  change (ResidueSpec.characterStar χ p.val * w p.val) ^ (m : ℕ) / ResidueSpec.characterStar ξ p.val = _
  rw [he, mul_pow, mul_comm ((ResidueSpec.characterStar χ p.val) ^ (m : ℕ)), mul_div_cancel_right, Circle.exp_natCast_mul]
  exact congrArg (fun z : Circle => z ^ (m : ℕ)) (Circle.exp_arg (w p.val)).symm

private theorem primeAngleEstimates (χ : ModelCharacter) (w : Phase) (m : Positive)
    (hw : ResidueSpec.AdmissiblePhase w) :
    letI : NeZero (χ.level : ℕ) := ⟨χ.level.ne_zero⟩
    let ξ := primitiveModel (χ.character ^ (m : ℕ))
    let w' := (ResidueSpec.characterStar χ * w) ^ (m : ℕ) / ResidueSpec.characterStar ξ
    let Δ := fun p : Nat.Primes => (m : ℝ) * ResidueSpec.principalAngle w p - ResidueSpec.principalAngle w' p
    ResidueSpec.AdmissiblePhase w' ∧
      (∀ p : Nat.Primes, ¬ p.val ∣ (χ.level : ℕ) → ∃ k : ℤ,
        Δ p = (k : ℝ) * (2 * Real.pi)) ∧
      Summable (fun p : Nat.Primes =>
        if ¬ p.val ∣ (χ.level : ℕ) ∧ Δ p ≠ 0 then (p.val : ℝ)⁻¹ else 0) ∧
      Summable (fun p : Nat.Primes => |Δ p * ResidueSpec.valuationMean p|) := by
  classical
  intro ξ w' Δ
  have hpw : ∀ p : Nat.Primes, ¬ p.val ∣ (χ.level : ℕ) →
      w' p.val = Circle.exp ((m : ℝ) * ResidueSpec.principalAngle w p) :=
    primeAnglePower χ w m
  have hfinite : ∀ᶠ p : Nat.Primes in Filter.cofinite, ¬ p.val ∣ (χ.level : ℕ) := by
    apply Set.Finite.subset ((χ.level : ℕ).divisors.finite_toSet.preimage
      (show Function.Injective (Subtype.val : Nat.Primes → ℕ) from Subtype.val_injective).injOn)
    intro p hp
    change ¬ ¬ p.val ∣ (χ.level : ℕ) at hp
    exact Nat.mem_divisors.mpr ⟨not_not.mp hp, χ.level.ne_zero⟩
  have hscaled : Summable (fun p : Nat.Primes => ((m : ℝ) * ResidueSpec.principalAngle w p) ^ 2 / p.val) := by
    have h := (show Summable _ from hw).mul_left ((m : ℝ) ^ 2)
    convert h using 1
    ext p
    ring
  have hw' : ResidueSpec.AdmissiblePhase w' := by
    let f := fun p : Nat.Primes => if ¬ p.val ∣ (χ.level : ℕ) then
      (ResidueSpec.principalAngle w' p) ^ 2 / (p.val : ℝ) else 0
    have hf : Summable f := by
      apply hscaled.of_nonneg_of_le
      · intro p
        dsimp [f]
        split <;> positivity
      · intro p
        dsimp [f]
        by_cases hp : p.val ∣ (χ.level : ℕ)
        · rw [ite_eq_right (not_not.mpr hp)]
          positivity
        · rw [ite_eq_left hp]
          apply div_le_div_of_nonneg_right _ (by positivity : 0 ≤ (p.val : ℝ))
          change Complex.arg (w' p.val : ℂ) ^ 2 ≤ _
          rw [hpw p hp]
          exact sq_le_sq.mpr (angleOfExpAbs _)
    exact hf.congr_cofinite (hfinite.mono fun p hp => by simp [f, hp])
  have hwrap (p : Nat.Primes) (hp : ¬ p.val ∣ (χ.level : ℕ)) : ∃ k : ℤ,
      Δ p = (k : ℝ) * (2 * Real.pi) := by
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp ((hpw p hp).symm.trans
      (Circle.exp_arg (w' p.val)).symm)
    exact ⟨k, sub_eq_iff_eq_add.mpr (hk.trans (add_comm _ _))⟩
  let g (p : Nat.Primes) :=
    if ¬ p.val ∣ (χ.level : ℕ) ∧ Δ p ≠ 0 then (p.val : ℝ)⁻¹ else 0
  have hg : Summable g := by
    apply (hscaled.mul_left (Real.pi ^ 2)⁻¹).of_nonneg_of_le
    · intro p
      dsimp [g]
      split <;> positivity
    · intro p
      dsimp [g]
      split_ifs with hp
      · have hlarge : Real.pi ≤ |(m : ℝ) * ResidueSpec.principalAngle w p| := by
          by_contra! he
          apply hp.2
          change (m : ℝ) * ResidueSpec.principalAngle w p - Complex.arg (w' p.val : ℂ) = 0
          rw [hpw p hp.1, Circle.arg_exp (neg_lt_of_abs_lt he) (lt_of_abs_lt he).le, sub_self]
        have hsq : Real.pi ^ 2 ≤ ((m : ℝ) * ResidueSpec.principalAngle w p) ^ 2 := by
          nlinarith [sq_abs ((m : ℝ) * ResidueSpec.principalAngle w p), Real.pi_pos,
            abs_nonneg ((m : ℝ) * ResidueSpec.principalAngle w p)]
        rw [← mul_div_assoc, ← div_eq_inv_mul, ← one_div (p.val : ℝ)]
        exact (div_le_div_iff_of_pos_right (by exact_mod_cast p.property.pos : 0 < (p.val : ℝ))).mpr
          ((le_div_iff₀ (sq_pos_of_pos Real.pi_pos)).mpr (by simpa))
      · positivity
  refine ⟨hw', hwrap, hg, ?_⟩
  let C := ((m : ℝ) + 1) * Real.pi
  let f (p : Nat.Primes) := if ¬ p.val ∣ (χ.level : ℕ) then |Δ p * ResidueSpec.valuationMean p| else 0
  have hf : Summable f := by
    apply (hg.mul_left (2 * C)).of_nonneg_of_le
    · intro p
      dsimp [f]
      split <;> positivity
    · intro p
      by_cases hp : ¬ p.val ∣ (χ.level : ℕ) ∧ Δ p ≠ 0
      · change (if ¬ p.val ∣ (χ.level : ℕ) then |Δ p * ResidueSpec.valuationMean p| else 0) ≤
          (2 * C) * (if ¬ p.val ∣ (χ.level : ℕ) ∧ Δ p ≠ 0 then (p.val : ℝ)⁻¹ else 0)
        rw [ite_eq_left hp.1, ite_eq_left hp, abs_mul]
        have hm : 0 ≤ (m : ℝ) := by positivity
        have hp2 : 2 ≤ (p.val : ℝ) := by exact_mod_cast p.property.two_le
        have hmean : 0 ≤ ResidueSpec.valuationMean p := by unfold ResidueSpec.valuationMean; exact div_nonneg zero_le_one (by linarith)
        have hd : |Δ p| ≤ C := calc
          _ ≤ |(m : ℝ) * ResidueSpec.principalAngle w p| + |ResidueSpec.principalAngle w' p| := abs_sub _ _
          _ ≤ C := by
            rw [abs_mul, abs_of_nonneg hm]
            change (m : ℝ) * |Complex.arg (w p.val : ℂ)| + |Complex.arg (w' p.val : ℂ)| ≤
              ((m : ℝ) + 1) * Real.pi
            nlinarith [mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi (w p.val : ℂ)) hm,
              Complex.abs_arg_le_pi (w' p.val : ℂ)]
        rw [abs_of_nonneg hmean, mul_comm (2 : ℝ) C, mul_assoc]
        apply (mul_le_mul_of_nonneg_right hd hmean).trans
        apply mul_le_mul_of_nonneg_left _ (by dsimp [C]; positivity)
        unfold ResidueSpec.valuationMean
        rw [← div_eq_mul_inv]
        apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
        linarith
      · by_cases hq : ¬ p.val ∣ (χ.level : ℕ)
        · have hz : Δ p = 0 := by by_contra hh; exact hp ⟨hq, hh⟩
          simp [f, g, hq, hz]
        · rw [not_not] at hq
          simp [f, g, hq]
  exact hf.congr_cofinite (hfinite.mono fun p hp => by simp [f, hp])

open private conductorPartPos conductorPartFactorization primesThroughTendsto valuationDiagonal stripConductorMul from
  MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LocalSeries
open private phase_prod phase_pow from
  MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.ResidueBackground
open Filter

set_option backward.isDefEq.respectTransparency false in
private theorem localCharacterPower (χ : ModelCharacter) (m : Positive) :
    letI : NeZero (χ.level : ℕ) := ⟨χ.level.ne_zero⟩
    let ξ := primitiveModel (χ.character ^ (m : ℕ))
    ∀ᵐ z ∂ResidueSpec.residueHaar, ∀ h : ℤ,
      ResidueSpec.localCharacter χ (ResidueSpec.translate h z) ^ (m : ℕ) *
        ResidueSpec.characterStar ξ
          (ResidueSpec.conductorPart χ (ResidueSpec.translate h z)) =
      ResidueSpec.localCharacter ξ (ResidueSpec.translate h z) := by
  classical
  intro ξ
  letI : NeZero (ξ.level : ℕ) := ⟨ξ.level.ne_zero⟩
  have hq : (ξ.level : ℕ) ∣ (χ.level : ℕ) := (χ.character ^ (m : ℕ)).conductor_dvd_level
  filter_upwards [LocalSeries.stripConductorAE χ, LocalSeries.stripConductorAE ξ] with z hz hz' h
  let y := ResidueSpec.translate h z
  obtain ⟨hχeq, hχunit⟩ := hz h
  obtain ⟨hξeq, hξunit⟩ := hz' h
  let cχ := ResidueSpec.conductorPart χ y
  let cξ := ResidueSpec.conductorPart ξ y
  have hχ0 : cχ ≠ 0 := (conductorPartPos χ y).ne'
  have hξ0 : cξ ≠ 0 := (conductorPartPos ξ y).ne'
  have hc : cξ ∣ cχ := by
    apply (Nat.factorization_le_iff_dvd hξ0 hχ0).mp
    intro p
    by_cases hp : p.Prime
    · rw [show cξ.factorization p = _ from conductorPartFactorization ξ y ⟨p, hp⟩,
        show cχ.factorization p = _ from conductorPartFactorization χ y ⟨p, hp⟩]
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact (h2 (Nat.primeFactors_mono hq χ.level.ne_zero h1)).elim
      · exact Nat.zero_le _
      · exact le_rfl
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  obtain ⟨k, hk⟩ := hc
  have hstrip : ResidueSpec.stripConductor ξ y =
      (k : ResidueSpec.ProfiniteInt) * ResidueSpec.stripConductor χ y := by
    funext p
    have hs := congrFun (hξeq.trans hχeq.symm) p
    change (cξ : OrdinaryV89.PrimeIntegers p) * ResidueSpec.stripConductor ξ y p =
      (cχ : OrdinaryV89.PrimeIntegers p) * ResidueSpec.stripConductor χ y p at hs
    rw [hk, Nat.cast_mul, mul_assoc] at hs
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hξ0) hs
  have hs : ResidueSpec.residue (ξ.level : ℕ) (ResidueSpec.stripConductor ξ y) =
      (k : ZMod (ξ.level : ℕ)) *
        ZMod.castHom hq (ZMod (ξ.level : ℕ))
          (ResidueSpec.residue (χ.level : ℕ) (ResidueSpec.stripConductor χ y)) := by
    rw [hstrip, map_mul, map_natCast, OrdinaryV89.ProfiniteInt.residue_compatible]
  have hkunit : IsUnit (k : ZMod (ξ.level : ℕ)) :=
    isUnit_of_mul_isUnit_left (hs ▸ hξunit)
  have hkχ : (ResidueSpec.characterStar ξ k : ℂ) = ξ.character (k : ZMod (ξ.level : ℕ)) := by
    have hk0 : 0 < k := Nat.pos_of_ne_zero fun h0 => hχ0 (by simp [hk, h0])
    have hcop := (ZMod.isUnit_iff_coprime k (ξ.level : ℕ)).mp hkunit
    exact ShiftLimits.Phase.characterStar_apply_coprime ξ k hk0 (ξ.primitive.symm ▸ hcop)
  have hone : ResidueSpec.characterStar ξ cξ = 1 := by
    let f := fun p : ℕ => p ^ (if hp : p.Prime then
      ResidueSpec.valuation (⟨p, hp⟩ : Nat.Primes) y else 0)
    have hcξ : cξ = ∏ p ∈ (ξ.level : ℕ).primeFactors, f p := by
      change (∏ p : (ξ.level : ℕ).primeFactors, _) = _
      rw [← Finset.prod_coe_sort _ (fun p => f p)]
      apply Finset.prod_congr rfl
      intro p _
      simp [f, (Nat.mem_primeFactors.mp p.property).1]
      all_goals rfl
    rw [hcξ, phase_prod _ (fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _)]
    apply Finset.prod_eq_one
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    change ResidueSpec.characterStar ξ (p ^ (if hp : p.Prime then
      ResidueSpec.valuation (⟨p, hp⟩ : Nat.Primes) y else 0)) = 1
    rw [dite_eq_left hpp, phase_pow _ hpp.pos,
      (ShiftLimits.Phase.characterStar_apply_prime ξ p hpp).2
        (ξ.primitive.symm ▸ Nat.dvd_of_mem_primeFactors hp), one_pow]
  have heval :
      ξ.character (ZMod.castHom hq (ZMod (ξ.level : ℕ))
        (ResidueSpec.residue (χ.level : ℕ) (ResidueSpec.stripConductor χ y))) =
      χ.character (ResidueSpec.residue (χ.level : ℕ) (ResidueSpec.stripConductor χ y)) ^ (m : ℕ) := by
    let t := ResidueSpec.residue (χ.level : ℕ) (ResidueSpec.stripConductor χ y)
    let u := hχunit.unit
    have ht : (u : ZMod (χ.level : ℕ)) = t := hχunit.unit_spec
    change ξ.character _ = χ.character t ^ (m : ℕ)
    rw [← ht]
    have he := DFunLike.congr_fun (χ.character ^ (m : ℕ)).changeLevel_primitiveCharacter
      (u : ZMod (χ.level : ℕ))
    rw [DirichletCharacter.changeLevel_eq_cast_of_dvd _ _ u,
      MulChar.pow_apply' _ m.ne_zero] at he
    exact he
  change ResidueSpec.localCharacter χ y ^ (m : ℕ) * ResidueSpec.characterStar ξ cχ =
    ResidueSpec.localCharacter ξ y
  apply Subtype.ext
  rw [Circle.coe_mul, Circle.coe_pow]
  have hcc : ResidueSpec.characterStar ξ cχ = ResidueSpec.characterStar ξ k := by
    rw [hk, (ResidueSpec.characterStar ξ).map_mul (Nat.pos_of_ne_zero hξ0)
      (Nat.pos_of_ne_zero fun h0 => hχ0 (by simp [hk, h0])), hone, one_mul]
  rw [hcc, hkχ]
  unfold ResidueSpec.localCharacter
  dsimp only
  rw [dite_eq_left (show IsUnit (ResidueSpec.residue (χ.level : ℕ) (ResidueSpec.stripConductor χ y)) from hχunit),
    dite_eq_left (show IsUnit (ResidueSpec.residue (ξ.level : ℕ) (ResidueSpec.stripConductor ξ y)) from hξunit)]
  change _ = ξ.character (ResidueSpec.residue _ _)
  rw [hs, map_mul, heval, mul_comm]


private theorem expFinsetSum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    Circle.exp (∑ i ∈ s, f i) = ∏ i ∈ s, Circle.exp (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, Circle.exp_add, ih]

set_option backward.isDefEq.respectTransparency false in
private theorem expValuationCorrection (χ : ModelCharacter) (w : Phase) (m : Positive)
    (N : ℕ) (hN : (χ.level : ℕ) ≤ N) (z : ProfiniteInt) :
    letI : NeZero (χ.level : ℕ) := ⟨χ.level.ne_zero⟩
    let ξ := primitiveModel (χ.character ^ (m : ℕ))
    let w' := (ResidueSpec.characterStar χ * w) ^ (m : ℕ) / ResidueSpec.characterStar ξ
    let Δ := fun p : Nat.Primes => (m : ℝ) * ResidueSpec.principalAngle w p -
      ResidueSpec.principalAngle w' p
    Circle.exp (∑ p ∈ primesThrough N, Δ p * (ResidueSpec.valuation p z : ℝ)) =
      ResidueSpec.characterStar ξ (ResidueSpec.conductorPart χ z) := by
  classical
  intro ξ w' Δ
  let q := (χ.level : ℕ)
  let J := q.primeFactors
  let e : J → Nat.Primes := fun p => ⟨p.val, Nat.prime_of_mem_primeFactors p.property⟩
  have he : Function.Injective e := fun a b h => Subtype.ext (congrArg (fun p : Nat.Primes => p.val) h)
  let S : Finset Nat.Primes := Finset.univ.map ⟨e, he⟩
  have hm (p : Nat.Primes) : p ∈ S ↔ p.val ∣ q := by
    simp only [S, Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨fun ⟨a, ha⟩ => (congrArg Subtype.val ha) ▸ Nat.dvd_of_mem_primeFactors a.property,
      fun hd => ⟨⟨p.val, Nat.mem_primeFactors.mpr ⟨p.property, hd, χ.level.ne_zero⟩⟩, rfl⟩⟩
  have hS : S ⊆ primesThrough N := by
    intro p hp
    have hle := (Nat.le_of_dvd χ.level.pos ((hm p).mp hp)).trans hN
    exact Finset.mem_subtype.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
  have hΔ (p : Nat.Primes) :
      Circle.exp (Δ p) =
        ResidueSpec.characterStar ξ p.val / (ResidueSpec.characterStar χ p.val) ^ (m : ℕ) := by
    change Circle.exp ((m : ℝ) * Complex.arg (w p.val : ℂ) - Complex.arg (w' p.val : ℂ)) = _
    rw [Circle.exp_sub, Circle.exp_natCast_mul, Circle.exp_arg, Circle.exp_arg]
    change w p.val ^ (m : ℕ) /
      ((ResidueSpec.characterStar χ p.val * w p.val) ^ (m : ℕ) /
        ResidueSpec.characterStar ξ p.val) = _
    rw [mul_pow, div_div_eq_mul_div, mul_comm (w p.val ^ (m : ℕ)),
      mul_div_mul_right_eq_div]
  rw [expFinsetSum, ← Finset.prod_subset hS]
  · simp only [S, Finset.prod_map, Function.Embedding.coeFn_mk]
    have hprod : ResidueSpec.characterStar ξ (ResidueSpec.conductorPart χ z) =
        ∏ p : J, ResidueSpec.characterStar ξ (e p).val ^ ResidueSpec.valuation (e p) z := by
      let f := fun p : ℕ => p ^ (if hp : p.Prime then
        ResidueSpec.valuation (⟨p, hp⟩ : Nat.Primes) z else 0)
      have hh : ResidueSpec.conductorPart χ z = ∏ p ∈ J, f p := by
        change (∏ p : J, _) = _
        rw [← Finset.prod_coe_sort J (fun p => f p)]
        apply Finset.prod_congr rfl
        intro p _
        simp [f, (Nat.mem_primeFactors.mp p.property).1]
        all_goals rfl
      rw [hh, phase_prod _ (fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _),
        ← Finset.prod_coe_sort]
      apply Finset.prod_congr rfl
      intro p _
      have hp := Nat.prime_of_mem_primeFactors p.property
      simpa [f, e, hp] using phase_pow (ResidueSpec.characterStar ξ) hp.pos
        (ResidueSpec.valuation (e p) z)
    rw [hprod]
    apply Finset.prod_congr rfl
    intro p _
    rw [mul_comm, Circle.exp_natCast_mul, hΔ,
      (ShiftLimits.Phase.characterStar_apply_prime χ p.val (e p).property).2
        (χ.primitive.symm ▸ Nat.dvd_of_mem_primeFactors p.property), one_pow, div_one]
  · intro p _ hp
    have hpq := fun h => hp ((hm p).mpr h)
    have h : Circle.exp (Δ p) = 1 := by
      change Circle.exp ((m : ℝ) * Complex.arg (w p.val : ℂ) - Complex.arg (w' p.val : ℂ)) = _
      rw [Circle.exp_sub, Circle.exp_natCast_mul, Circle.exp_arg, Circle.exp_arg,
        primeAnglePower χ w m p hpq, Circle.exp_natCast_mul]
      change w p.val ^ _ / Circle.exp (Complex.arg (w p.val : ℂ)) ^ _ = _
      rw [Circle.exp_arg, div_self']
    rw [mul_comm, Circle.exp_natCast_mul, h, one_pow]

theorem primitivePowerLocalFactor : primitivePowerLocalFactorStatement := by
  classical
  intro χ w m hw ξ w' Δ c
  obtain ⟨hw', hwrap, hmass, habs⟩ := primeAngleEstimates χ w m hw
  refine ⟨hw', hwrap, hmass, habs, ?_⟩
  rw [ae_all_iff]
  intro h
  let f (v : Phase) (ψ : ModelCharacter) (N : ℕ) (z : ProfiniteInt) :=
    ResidueSpec.localCharacter ψ (ResidueSpec.translate h z) *
      Circle.exp (ResidueSpec.centredPrimeSum (ResidueSpec.principalAngle v) N (ResidueSpec.translate h z))
  obtain ⟨ns, hns, h1⟩ := ((LocalSeries.localFactorVersions χ w hw).2 h).exists_seq_tendsto_ae'
  obtain ⟨ms, hms, h2⟩ := (((LocalSeries.localFactorVersions ξ w' hw').2 h).comp hns).exists_seq_tendsto_ae'
  have hc : Tendsto (fun N => Circle.exp (-(∑ p ∈ primesThrough N,
      Δ p * ResidueSpec.valuationMean p))) atTop (𝓝 c) := by
    exact Circle.exp.continuous.continuousAt.tendsto.comp
      (habs.of_abs.hasSum.comp primesThroughTendsto).neg
  filter_upwards [h1, h2, localCharacterPower χ m] with z hz hz' hchar
  have hL := ((hz.comp hms).pow (m : ℕ))
  have hR := ((hc.comp hns).comp hms).mul hz'
  apply tendsto_nhds_unique hL
  apply hR.congr'
  filter_upwards [(hns.comp hms).eventually_ge_atTop (χ.level : ℕ)] with j hj
  let N := ns (ms j)
  let y := ResidueSpec.translate h z
  change Circle.exp (-∑ p ∈ primesThrough N, Δ p * ResidueSpec.valuationMean p) *
    f w' ξ N z = f w χ N z ^ (m : ℕ)
  have hsum :
      (m : ℝ) * ResidueSpec.centredPrimeSum (ResidueSpec.principalAngle w) N y =
        (∑ p ∈ primesThrough N, Δ p * (ResidueSpec.valuation p y : ℝ)) +
        (-(∑ p ∈ primesThrough N, Δ p * ResidueSpec.valuationMean p) +
          ResidueSpec.centredPrimeSum (ResidueSpec.principalAngle w') N y) := by
    simp only [ResidueSpec.centredPrimeSum, Finset.mul_sum, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    dsimp [Δ]
    ring
  simp only [f]
  rw [mul_pow, ← Circle.exp_natCast_mul, hsum, Circle.exp_add, Circle.exp_add,
    expValuationCorrection χ w m N hj y]
  have he := hchar h
  change ResidueSpec.localCharacter χ y ^ (m : ℕ) *
    ResidueSpec.characterStar ξ (ResidueSpec.conductorPart χ y) =
    ResidueSpec.localCharacter ξ y at he
  change Circle.exp (-∑ p ∈ primesThrough N, Δ p * ResidueSpec.valuationMean p) *
      (ResidueSpec.localCharacter ξ y *
      Circle.exp (ResidueSpec.centredPrimeSum (ResidueSpec.principalAngle w') N y)) =
    ResidueSpec.localCharacter χ y ^ (m : ℕ) *
      (ResidueSpec.characterStar ξ (ResidueSpec.conductorPart χ y) *
        (Circle.exp (-∑ p ∈ primesThrough N, Δ p * ResidueSpec.valuationMean p) *
          Circle.exp (ResidueSpec.centredPrimeSum (ResidueSpec.principalAngle w') N y)))
  rw [← mul_assoc (ResidueSpec.localCharacter χ y ^ (m : ℕ)), he]
  ac_rfl

end Arithmetic

section Model

open PhaseModelSpec PolynomialSpec
open ShiftLimits.ProcessSpec (iid circleHaar Stationary)

private theorem mapProbabilityComp {E F G : Type*}
    [MeasurableSpace E] [MeasurableSpace F] [MeasurableSpace G]
    (μ : ProbabilityMeasure E) {f : E → F} {g : F → G}
    (hf : Measurable f) (hg : Measurable g) : (μ.map f).map g = μ.map (g ∘ f) := by
  apply ProbabilityMeasure.toMeasure_injective
  simpa only [ProbabilityMeasure.toMeasure_map] using
    Measure.map_map hg hf (μ := (μ : Measure E))

private abbrev residueProbability : ProbabilityMeasure ResidueSpec.ProfiniteInt :=
  ⟨ResidueSpec.residueHaar, inferInstance⟩

private def backgroundWord (χ : ResidueSpec.ModelCharacter) (w : Phase)
    (x : ResidueSpec.ProfiniteInt × (ℝ × Path Circle)) : Path Circle :=
  fun h => ResidueSpec.localFactorPath χ w x.1 h * x.2.2 h

private theorem measurableBackgroundWord (χ : ResidueSpec.ModelCharacter) (w : Phase) :
    Measurable (backgroundWord χ w) := by
  apply Measurable.of_eval
  intro h
  exact ((measurable_pi_apply h).comp ((measurableLocalFactorPath χ w).comp measurable_fst)).mul
    ((measurable_pi_apply h).comp measurable_snd.snd)

private theorem noiseRepresentationOfModel (χ : ResidueSpec.ModelCharacter) (w : Phase)
    (ν : ProbabilityMeasure (ℝ × Path Circle)) (ρ : ProbabilityMeasure Circle)
    (hν : (∃ t η, ν = PolynomialSpec.fixedPhasePositionLaw t η) ∨
        (∃ d β, ν = PolynomialSpec.polynomialPhasePositionLaw d β)) :
    IsNoiseRepresentation
      ((PhaseModelSpec.poweredPhaseMarkedLaw χ w ν ρ).map (fun x => x.2.2))
      ((residueProbability.prod ν).map (backgroundWord χ w)) ρ := by
  let μ := residueProbability.prod ν
  let f : (ResidueSpec.ProfiniteInt × (ℝ × Path Circle)) →
      Path ((ResidueSpec.ProfiniteInt × Circle) × ℝ) :=
    fun x h => ((ResidueSpec.translate h x.1, x.2.2 h), x.2.1)
  let g : Path ((ResidueSpec.ProfiniteInt × Circle) × ℝ) → Path Circle :=
    fun x h => ResidueSpec.localFactor χ w (x h).1.1 * (x h).1.2
  have hf : Measurable f := by
    exact Measurable.of_eval (fun h =>
      ((((measurable_id.add_const (ResidueSpec.diagonal h) : Measurable (ResidueSpec.translate h))).comp measurable_fst).prodMk
        ((measurable_pi_apply h).comp measurable_snd.snd)).prodMk measurable_snd.fst)
  have hg : Measurable g := by
    apply Measurable.of_eval
    intro h
    have hlocal : Measurable (ResidueSpec.localFactor χ w) :=
      (measurableLocalCharacter χ).mul
        (Circle.exp.continuous.measurable.comp (measurableCentredSeries _))
    exact (hlocal.comp (measurable_pi_apply h).fst.fst).mul (measurable_pi_apply h).fst.snd
  have hgf : g ∘ f = backgroundWord χ w := rfl
  obtain ⟨hs, h0⟩ := markedResiduePhaseEntropyZero ν hν
  change Stationary (μ.map f) at hs
  change EntropySpec.processEntropy (μ.map f) = 0 at h0
  rw [← hgf, ← mapProbabilityComp μ hf hg]
  refine ⟨?_, ?_, ?_⟩
  · change ((μ.map f).map g).map ShiftLimits.ProcessSpec.shift = _
    rw [mapProbabilityComp _ hg ShiftLimits.measurable_shift,
      show ShiftLimits.ProcessSpec.shift ∘ g = g ∘ ShiftLimits.ProcessSpec.shift from rfl,
      ← mapProbabilityComp _ ShiftLimits.measurable_shift hg, hs]
  · have he := processEntropyFactorLe (μ.map f) hs g hg (ae_of_all _ fun _ => rfl)
    rw [h0] at he
    exact le_antisymm he bot_le
  · rw [mapProbabilityComp μ hf hg, hgf]
    let A := ResidueSpec.ProfiniteInt × (ℝ × Path Circle)
    let a : A × Path Circle ≃ᵐ ResidueSpec.ProfiniteInt × ((ℝ × Path Circle) × Path Circle) :=
      MeasurableEquiv.prodAssoc
    have hA := (measurePreserving_prodAssoc (residueProbability : Measure ResidueSpec.ProfiniteInt)
      ν.toMeasure (iid ρ : Measure (Path Circle))).map_eq
    apply ProbabilityMeasure.toMeasure_injective
    simp only [representedLaw, productRealization, ProbabilityMeasure.toMeasure_map]
    change Measure.map _ (Measure.map _ (residueProbability.toMeasure.prod
          (ν.toMeasure.prod (iid ρ).toMeasure))) =
      Measure.map _ ((Measure.map (backgroundWord χ w) μ.toMeasure).prod (iid ρ).toMeasure)
    rw [← hA, Measure.map_map (measurablePoweredPhaseSample χ w) a.measurable,
      Measure.map_map measurable_snd.snd ((measurablePoweredPhaseSample χ w).comp a.measurable)]
    conv_rhs =>
      rw [← Measure.map_id (μ := (iid ρ : Measure (Path Circle))),
        Measure.map_prod_map _ _ (measurableBackgroundWord χ w) measurable_id,
        Measure.map_map
          (show Measurable multiplyPaths from Measurable.of_eval fun h =>
            ((measurable_pi_apply h).comp measurable_fst).mul
              ((measurable_pi_apply h).comp measurable_snd))
          ((measurableBackgroundWord χ w).prodMap measurable_id)]
    rfl

private theorem diracOneStabilizer :
    NoiseSpec.stabilizer (⟨Measure.dirac (1 : Circle), inferInstance⟩ : ProbabilityMeasure Circle)
      = {1} := by
  ext z
  change NoiseSpec.rotateLaw z ⟨Measure.dirac 1, inferInstance⟩ =
    ⟨Measure.dirac 1, inferInstance⟩ ↔ z = 1
  constructor
  · intro h
    have hh := congrArg ProbabilityMeasure.toMeasure h
    change (Measure.dirac (1 : Circle)).map (fun x => z * x) = Measure.dirac 1 at hh
    rw [Measure.map_dirac' (show Measurable (fun x : Circle => z * x) from measurable_const.mul measurable_id), mul_one] at hh
    exact MeasureTheory.injective_dirac hh
  · rintro rfl
    apply ProbabilityMeasure.toMeasure_injective
    change (Measure.dirac (1 : Circle)).map (fun x => 1 * x) = _
    simp

theorem normalizeFixedPrediction : normalizeFixedPredictionStatement := by
  intro b χ w t η hw hη ρ
  refine ⟨diracOneStabilizer, ⟨hw, hη⟩, ?_⟩
  let ν := PolynomialSpec.fixedPhasePositionLaw t η
  have hy := noiseRepresentationOfModel χ w ν ρ (Or.inl ⟨t, η, rfl⟩)
  have hi := observablePowerIndex hy diracOneStabilizer
  change PowerIndexSpec.powerIndex ((PhaseModelSpec.liftMarkedPhase b
    (PhaseModelSpec.poweredPhaseMarkedLaw χ w ν ρ)).map (fun x => x.2.2)) = _
  rw [liftMarkedPhaseObserved, indexOfLift, hi, mul_one]

open private lowerAnglesExp measurable_evaluateLowerPhases haar from
  MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PolynomialStationary

private local instance : (circleHaar : Measure Circle).IsHaarMeasure := by
  change OrdinaryV89.AffineRecords.circleLaw.IsHaarMeasure
  unfold OrdinaryV89.AffineRecords.circleLaw
  infer_instance

private theorem circlePowerPreserving (m : Positive) :
    MeasurePreserving (fun z : Circle => z ^ (m : ℕ)) (circleHaar : Measure Circle)
      (circleHaar : Measure Circle) := by
  refine (powMonoidHom (α := Circle) (m : ℕ)).measurePreserving
    (continuous_id.pow _) ?_ rfl
  intro z
  obtain ⟨t, ht⟩ := Circle.exp_surjective z
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast m.ne_zero
  exact ⟨Circle.exp (t / (m : ℝ)), by
    change (Circle.exp _) ^ (m : ℕ) = _
    rw [← Circle.exp_natCast_mul, mul_div_cancel₀ _ hm, ht]⟩

private def powerRotatePosition (m : Positive) (c : Circle)
    (x : ℝ × Path Circle) : ℝ × Path Circle :=
  (x.1, fun h => c * x.2 h ^ (m : ℕ))

private theorem measurablePowerRotatePosition (m : Positive) (c : Circle) :
    Measurable (powerRotatePosition m c) := by
  exact measurable_fst.prodMk (Measurable.of_eval fun h =>
    (measurable_const.mul (((measurable_pi_apply h).comp measurable_snd).pow_const _)))

private theorem powerRotatePolynomial (m d : Positive) (c : Circle) (β : ℝ) :
    (PolynomialSpec.polynomialPhasePositionLaw d β).map (powerRotatePosition m c) =
      PolynomialSpec.polynomialPhasePositionLaw d ((m : ℝ) * β) := by
  classical
  let ν := (PolynomialSpec.unitIntervalUniform : Measure ℝ).prod
    (PolynomialStationarySpec.lowerPhaseHaar d)
  let F (β : ℝ) (x : ℝ × (Fin (d : ℕ) → Circle)) : ℝ × Path Circle :=
    (x.1, PolynomialStationarySpec.evaluateLowerPhases d β x.1 x.2)
  have hF (β : ℝ) : Measurable (F β) :=
    measurable_fst.prodMk (measurable_evaluateLowerPhases d β)
  have hν (β : ℝ) : Measure.map (F β) ν =
      (PolynomialSpec.polynomialPhasePositionLaw d β : Measure _) := by
    have hmap := (MeasurePreserving.id (PolynomialSpec.unitIntervalUniform : Measure ℝ)).prod
      (lowerAnglesExp d)
    change Measure.map (F β) ((PolynomialSpec.unitIntervalUniform : Measure ℝ).prod
      (PolynomialStationarySpec.lowerPhaseHaar d)) = Measure.map _ (PolynomialSpec.polynomialInputLaw d).toMeasure
    rw [← hmap.map_eq, Measure.map_map (hF β) hmap.measurable]
    congr 1
    funext x
    exact Prod.ext rfl (funext fun h => evaluateLowerPhasesExp d β x.1 x.2 h)
  let T (x : Fin (d : ℕ) → Circle) (a : Fin (d : ℕ)) :=
    (if a = 0 then c else 1) * x a ^ (m : ℕ)
  have hT : MeasurePreserving T (PolynomialStationarySpec.lowerPhaseHaar d)
      (PolynomialStationarySpec.lowerPhaseHaar d) :=
    measurePreserving_pi _ _ fun a =>
      (measurePreserving_mul_left (circleHaar : Measure Circle) _).comp (circlePowerPreserving m)
  let : SFinite (PolynomialStationarySpec.lowerPhaseHaar d) :=
    inferInstanceAs (SFinite (Measure.pi (fun _ : Fin (d : ℕ) => (circleHaar : Measure Circle))))
  have hprod : MeasurePreserving (Prod.map id T) ν ν :=
    (MeasurePreserving.id (PolynomialSpec.unitIntervalUniform : Measure ℝ)).prod hT
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, ← hν, ← hν, Measure.map_map
    (measurablePowerRotatePosition m c) (hF β)]
  conv_rhs => rw [← hprod.map_eq, Measure.map_map (hF _) hprod.measurable]
  congr 1
  funext x
  apply Prod.ext
  · rfl
  funext h
  change c * (PolynomialStationarySpec.evaluateLowerPhases d β x.1 x.2 h) ^ (m : ℕ) =
    PolynomialStationarySpec.evaluateLowerPhases d ((m : ℝ) * β) x.1 (T x.2) h
  have hβ : PolynomialSpec.leadingPhaseCoefficient d ((m : ℝ) * β) x.1 =
      (m : ℝ) * PolynomialSpec.leadingPhaseCoefficient d β x.1 := by
    unfold PolynomialSpec.leadingPhaseCoefficient
    ring
  unfold PolynomialStationarySpec.evaluateLowerPhases
  rw [hβ, mul_pow, ← Circle.exp_natCast_mul, ← Finset.prod_pow, ← mul_assoc,
    ← mul_assoc (m : ℝ)]
  congr 1
  · have hrot : (∏ a : Fin (d : ℕ), (if a = 0 then c else 1) ^ (h ^ (a : ℕ))) = c := by
      rw [Finset.prod_eq_single 0]
      · simp
      · intro a _ ha
        simp [ha]
      · simp
    simp only [T, mul_zpow, Finset.prod_mul_distrib, hrot]
    congr 1
    apply Finset.prod_congr rfl
    intro a _
    rw [← zpow_natCast (x.2 a) (m : ℕ), ← zpow_mul,
      ← zpow_natCast (x.2 a ^ (h ^ (a : ℕ) : ℤ)) (m : ℕ), ← zpow_mul, mul_comm]

private theorem powerIid (m : Positive) (ρ : ProbabilityMeasure Circle) :
    (iid ρ).map (PowerLiftSpec.powerPath (m : ℕ)) =
      iid (ρ.map (fun z => z ^ (m : ℕ))) := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map _ (Measure.infinitePi (fun _ : ℤ => (ρ : Measure Circle))) =
    Measure.infinitePi (fun _ : ℤ => (ρ.map (fun z => z ^ (m : ℕ)) : Measure Circle))
  simp only [ProbabilityMeasure.toMeasure_map]
  exact Measure.infinitePi_map_pi _ (fun _ => (continuous_id.pow _).measurable)

private abbrev ModelInput := ResidueSpec.ProfiniteInt × (ℝ × Path Circle)

private def attachMarks (x : ModelInput) (v : Path Circle) : PhaseModelSpec.MarkedPhaseSample :=
  (x.1, x.2.1, v)

private theorem measurableAttach (x : ModelInput) : Measurable (attachMarks x) :=
  measurable_const.prodMk (measurable_const.prodMk measurable_id)

private def rotateWord (a : Path Circle) (v : Path Circle) : Path Circle :=
  fun h => a h * v h

private theorem measurableRotateWord (a : Path Circle) : Measurable (rotateWord a) :=
  Measurable.of_eval fun h => measurable_const.mul (measurable_pi_apply h)

private def conditionalWord (χ : ResidueSpec.ModelCharacter) (w : Phase)
    (ρ : ProbabilityMeasure Circle) (x : ModelInput) : ProcessLaw Circle :=
  (iid ρ).map (rotateWord (backgroundWord χ w x))

private def modelSample (χ : ResidueSpec.ModelCharacter) (w : Phase)
    (x : ModelInput × Path Circle) : PhaseModelSpec.MarkedPhaseSample :=
  attachMarks x.1 (rotateWord (backgroundWord χ w x.1) x.2)

private theorem measurableModelSample (χ : ResidueSpec.ModelCharacter) (w : Phase) :
    Measurable (modelSample χ w) := by
  refine measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk ?_)
  exact Measurable.of_eval fun h =>
    ((measurable_pi_apply h).comp ((measurableBackgroundWord χ w).comp measurable_fst)).mul
      ((measurable_pi_apply h).comp measurable_snd)

private def modelKernel (χ : ResidueSpec.ModelCharacter) (w : Phase)
    (ρ : ProbabilityMeasure Circle) : Kernel ModelInput PhaseModelSpec.MarkedPhaseSample :=
  (Kernel.id ×ₖ Kernel.const ModelInput (iid ρ).toMeasure).map (modelSample χ w)

private theorem modelKernelApply (χ : ResidueSpec.ModelCharacter) (w : Phase)
    (ρ : ProbabilityMeasure Circle) (x : ModelInput) :
    modelKernel χ w ρ x = (Measure.map (attachMarks x) (conditionalWord χ w ρ x).toMeasure) := by
  rw [modelKernel, Kernel.map_apply _ (measurableModelSample χ w), Kernel.prod_apply,
    Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map (measurableModelSample χ w) measurable_prodMk_left,
    conditionalWord, ProbabilityMeasure.toMeasure_map,
    Measure.map_map (measurableAttach x) (measurableRotateWord _)]
  rfl

private theorem modelMeasure (χ : ResidueSpec.ModelCharacter) (w : Phase)
    (ν : ProbabilityMeasure (ℝ × Path Circle)) (ρ : ProbabilityMeasure Circle) :
    (PhaseModelSpec.poweredPhaseMarkedLaw χ w ν ρ).toMeasure =
      modelKernel χ w ρ ∘ₘ (residueProbability.prod ν).toMeasure := by
  rw [modelKernel, ← Measure.map_comp _ _ (measurableModelSample χ w),
    ← Measure.compProd_eq_comp_prod, Measure.compProd_const]
  let a : ModelInput × Path Circle ≃ᵐ ResidueSpec.ProfiniteInt × ((ℝ × Path Circle) × Path Circle) :=
    MeasurableEquiv.prodAssoc
  have hA := (measurePreserving_prodAssoc (residueProbability : Measure ResidueSpec.ProfiniteInt)
    ν.toMeasure (iid ρ).toMeasure).map_eq
  let M : ProbabilityMeasure (ResidueSpec.ProfiniteInt × ((ℝ × Path Circle) × Path Circle)) :=
    ⟨ResidueSpec.residueHaar.prod (ν.toMeasure.prod (iid ρ).toMeasure), inferInstance⟩
  change (M.map (fun x => (x.1, x.2.1.1, PhaseModelSpec.poweredPhaseWord χ w x.1 x.2.1.2 x.2.2))).toMeasure = _
  rw [ProbabilityMeasure.toMeasure_map]
  change Measure.map _ (residueProbability.toMeasure.prod (ν.toMeasure.prod (iid ρ).toMeasure))
    = Measure.map _ ((residueProbability.prod ν).toMeasure.prod (iid ρ).toMeasure)
  rw [← hA, Measure.map_map (measurablePoweredPhaseSample χ w) a.measurable]
  rfl

open private markedRootProduct measurableMarkReassoc from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PhaseModel

private abbrev markedLiftKernel (b : Positive) :
    Kernel PhaseModelSpec.MarkedPhaseSample PhaseModelSpec.MarkedPhaseSample :=
  (markedRootProduct b).map (fun x => (x.1.1, x.1.2, x.2))

private theorem markedLiftKernelAttach (b : Positive) (x : ModelInput)
    (Y : ProcessLaw Circle) :
    markedLiftKernel b ∘ₘ (Y.toMeasure.map (attachMarks x)) =
      (NoiseSpec.liftProcessLaw b Y).toMeasure.map (attachMarks x) := by
  rw [← Measure.deterministic_comp_eq_map (measurableAttach x), Measure.comp_assoc,
    ← Measure.deterministic_comp_eq_map (measurableAttach x)]
  change _ = Kernel.deterministic (attachMarks x) (measurableAttach x) ∘ₘ
    (NoiseSpec.rootProcessKernel b ∘ₘ Y.toMeasure)
  rw [Measure.comp_assoc]
  congr 1
  rw [Kernel.comp_deterministic_eq_comap, Kernel.deterministic_comp_eq_map]
  ext v : 1
  rw [Kernel.comap_apply, Kernel.map_apply _ (measurableAttach x),
    markedLiftKernel, Kernel.map_apply _ measurableMarkReassoc, markedRootProduct,
    Kernel.prod_apply, Kernel.deterministic_apply, Kernel.comap_apply, Measure.dirac_prod,
    Measure.map_map measurableMarkReassoc measurable_prodMk_left]
  rfl

private theorem liftPowerOfDivisible (b m : Positive) (Y : ProcessLaw Circle)
    (hY : ∀ a ∈ momentExponents Y, (m : ℤ) ∣ a) :
    NoiseSpec.liftProcessLaw b Y =
      NoiseSpec.liftProcessLaw (m * b) (PowerLiftSpec.powerLaw (m : ℕ) Y) := by
  have h := PowerLift.liftOfDivisibleExponents (NoiseSpec.liftProcessLaw b Y) (m * b)
    (fun a ha => by
      change a ∈ momentExponents (liftProcessLaw b Y) at ha
      rw [supportOfLift] at ha
      obtain ⟨k, hk, rfl⟩ := ha
      obtain ⟨l, rfl⟩ := hY k hk
      exact ⟨l, by push_cast; ring⟩)
  rwa [powerOfLift] at h

private theorem conditionalWordMoments (χ : ResidueSpec.ModelCharacter) (w : Phase)
    (ρ : ProbabilityMeasure Circle) (x : ModelInput) (H : Finset ℤ) (a : ℤ → ℤ) :
    processMoment (conditionalWord χ w ρ x) H a =
      ∏ h ∈ H, NoiseSpec.fourierMoment (NoiseSpec.rotateLaw (backgroundWord χ w x h) ρ) (a h) := by
  let P := conditionalWord χ w ρ x
  let v (h : ℤ) := NoiseSpec.rotateLaw (backgroundWord χ w x h) ρ
  apply (ShiftLimits.torusLaw_eq_product_iff_moments P v).mp _ H a
  change Measure.map _ (Measure.infinitePi (fun _ : ℤ => (ρ : Measure Circle))) =
    Measure.infinitePi (fun h => (v h).toMeasure)
  simp only [v, NoiseSpec.rotateLaw, ShiftLimits.ProcessSpec.rotateLaw, ProbabilityMeasure.toMeasure_map]
  exact Measure.infinitePi_map_pi _ (fun _ => measurable_const.mul measurable_id)

private theorem conditionalDivisibility (χ : ResidueSpec.ModelCharacter) (w : Phase)
    (ρ : ProbabilityMeasure Circle) (m : Positive)
    (hG : NoiseSymmetrySpec.fourierSupportGroup ρ = AddSubgroup.zmultiples (m : ℤ))
    (x : ModelInput) : ∀ a ∈ momentExponents (conditionalWord χ w ρ x), (m : ℤ) ∣ a := by
  rintro a ⟨_, H, c, h, hh, rfl, hp⟩
  rw [conditionalWordMoments] at hp
  have hm : NoiseSpec.fourierMoment ρ (c h) ≠ 0 := by
    intro he
    apply hp
    apply Finset.prod_eq_zero hh
    rw [NoiseSymmetry.fourierMoment_rotateLaw, he, mul_zero]
  exact Int.mem_zmultiples_iff.mp (hG ▸ AddSubgroup.subset_closure hm)

private def markPower (m : Positive) (x : PhaseModelSpec.MarkedPhaseSample) :
    PhaseModelSpec.MarkedPhaseSample :=
  (x.1, x.2.1, PowerLiftSpec.powerPath (m : ℕ) x.2.2)

private theorem measurableMarkPower (m : Positive) : Measurable (markPower m) :=
  measurable_fst.prodMk (measurable_snd.fst.prodMk
    ((PowerLift.measurable_powerPath _).comp measurable_snd.snd))

private theorem markedLiftPower (χ : ResidueSpec.ModelCharacter) (w : Phase)
    (ν : ProbabilityMeasure (ℝ × Path Circle)) (ρ : ProbabilityMeasure Circle) (b m : Positive)
    (hG : NoiseSymmetrySpec.fourierSupportGroup ρ = AddSubgroup.zmultiples (m : ℤ)) :
    PhaseModelSpec.liftMarkedPhase b (PhaseModelSpec.poweredPhaseMarkedLaw χ w ν ρ) =
      PhaseModelSpec.liftMarkedPhase (m * b)
        ((PhaseModelSpec.poweredPhaseMarkedLaw χ w ν ρ).map (markPower m)) := by
  apply ProbabilityMeasure.toMeasure_injective
  change markedLiftKernel b ∘ₘ (PhaseModelSpec.poweredPhaseMarkedLaw χ w ν ρ).toMeasure =
    markedLiftKernel (m * b) ∘ₘ ((PhaseModelSpec.poweredPhaseMarkedLaw χ w ν ρ).map
      (markPower m)).toMeasure
  rw [ProbabilityMeasure.toMeasure_map, modelMeasure, Measure.map_comp _ _ (measurableMarkPower m),
    Measure.comp_assoc, Measure.comp_assoc]
  apply Measure.comp_congr
  apply ae_of_all
  intro x
  rw [Kernel.comp_apply, Kernel.comp_apply, Kernel.map_apply _ (measurableMarkPower m),
    modelKernelApply, markedLiftKernelAttach,
    Measure.map_map (measurableMarkPower m) (measurableAttach x)]
  have he : markPower m ∘ attachMarks x = attachMarks x ∘ PowerLiftSpec.powerPath (m : ℕ) := rfl
  rw [he, ← Measure.map_map (measurableAttach x) (PowerLift.measurable_powerPath _)]
  change _ = markedLiftKernel (m * b) ∘ₘ
    (PowerLiftSpec.powerLaw (m : ℕ) (conditionalWord χ w ρ x)).toMeasure.map (attachMarks x)
  rw [markedLiftKernelAttach, liftPowerOfDivisible b m _ (conditionalDivisibility χ w ρ m hG x)]

private theorem poweredMovingModel (χ : ResidueSpec.ModelCharacter) (w : Phase) (m d : Positive)
    (β : ℝ) (ρ : ProbabilityMeasure Circle) (hw : ResidueSpec.AdmissiblePhase w) :
    letI : NeZero (χ.level : ℕ) := ⟨χ.level.ne_zero⟩
    let ξ := PrimitivePartsSpec.primitiveModel (χ.character ^ (m : ℕ))
    let w' := (ResidueSpec.characterStar χ * w) ^ (m : ℕ) / ResidueSpec.characterStar ξ
    let ρ' := ρ.map (fun z => z ^ (m : ℕ))
    (PhaseModelSpec.poweredPhaseMarkedLaw χ w (PolynomialSpec.polynomialPhasePositionLaw d β) ρ).map
      (markPower m) =
      PhaseModelSpec.poweredPhaseMarkedLaw ξ w'
        (PolynomialSpec.polynomialPhasePositionLaw d ((m : ℝ) * β)) ρ' := by
  intro ξ w' ρ'
  let Δ := fun p : Nat.Primes => (m : ℝ) * ResidueSpec.principalAngle w p -
    ResidueSpec.principalAngle w' p
  let c := Circle.exp (-(∑' p : Nat.Primes, Δ p * ResidueSpec.valuationMean p))
  have hlocal : ∀ᵐ z ∂ResidueSpec.residueHaar, ∀ h : ℤ,
      (ResidueSpec.localFactorPath χ w z h) ^ (m : ℕ) =
        c * ResidueSpec.localFactorPath ξ w' z h :=
    (primitivePowerLocalFactor χ w m hw).2.2.2.2
  let ν := PolynomialSpec.polynomialPhasePositionLaw d β
  let T := Prod.map (id : ResidueSpec.ProfiniteInt → ResidueSpec.ProfiniteInt)
    (Prod.map (powerRotatePosition m c) (PowerLiftSpec.powerPath (m : ℕ)))
  have hT : Measurable T := measurable_id.prodMap
    ((measurablePowerRotatePosition m c).prodMap (PowerLift.measurable_powerPath _))
  let S (ψ : ResidueSpec.ModelCharacter) (v : Phase)
      (x : ResidueSpec.ProfiniteInt × ((ℝ × Path Circle) × Path Circle)) :
      PhaseModelSpec.MarkedPhaseSample :=
    (x.1, x.2.1.1, PhaseModelSpec.poweredPhaseWord ψ v x.1 x.2.1.2 x.2.2)
  have hS ψ v : Measurable (S ψ v) := measurablePoweredPhaseSample ψ v
  let μ := ResidueSpec.residueHaar.prod (ν.toMeasure.prod (iid ρ).toMeasure)
  have he : μ.map T =
      ResidueSpec.residueHaar.prod
        ((PolynomialSpec.polynomialPhasePositionLaw d ((m : ℝ) * β)).toMeasure.prod
          (iid ρ').toMeasure) := by
    change (ResidueSpec.residueHaar.prod (ν.toMeasure.prod (iid ρ).toMeasure)).map T = _
    change (ResidueSpec.residueHaar.prod (ν.toMeasure.prod (iid ρ).toMeasure)).map
      (Prod.map id (Prod.map (powerRotatePosition m c) (PowerLiftSpec.powerPath (m : ℕ)))) = _
    rw [← Measure.map_prod_map _ _ measurable_id
      ((measurablePowerRotatePosition m c).prodMap (PowerLift.measurable_powerPath _)),
      Measure.map_id, ← Measure.map_prod_map _ _
        (measurablePowerRotatePosition m c) (PowerLift.measurable_powerPath _)]
    have h1 := congrArg ProbabilityMeasure.toMeasure (powerRotatePolynomial m d c β)
    have h2 := congrArg ProbabilityMeasure.toMeasure (powerIid m ρ)
    rw [ProbabilityMeasure.toMeasure_map] at h1 h2
    rw [h1, h2]
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map, PhaseModelSpec.poweredPhaseMarkedLaw]
  change Measure.map (markPower m) (Measure.map (S χ w) μ) = _
  rw [Measure.map_map (measurableMarkPower m) (hS χ w)]
  change _ = Measure.map (S ξ w') (ResidueSpec.residueHaar.prod
    ((PolynomialSpec.polynomialPhasePositionLaw d ((m : ℝ) * β)).toMeasure.prod (iid ρ').toMeasure))
  rw [← he, Measure.map_map (hS ξ w') hT]
  apply Measure.map_congr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hlocal] with x hx
  refine Prod.ext rfl (Prod.ext rfl (funext fun h => ?_))
  change (ResidueSpec.localFactorPath χ w x.1 h * x.2.1.2 h * x.2.2 h) ^ (m : ℕ) =
    ResidueSpec.localFactorPath ξ w' x.1 h * (c * x.2.1.2 h ^ (m : ℕ)) * x.2.2 h ^ (m : ℕ)
  rw [mul_pow, mul_pow, hx h]
  ac_rfl

theorem normalizeMovingPrediction : normalizeMovingPredictionStatement := by
  intro b m χ w d β ρ hw hρ hstab ξ w' ρ' Y a
  let ν := PolynomialSpec.polynomialPhasePositionLaw d β
  have hY := noiseRepresentationOfModel χ w ν ρ (Or.inr ⟨d, β, rfl⟩)
  have hnorm := normalizeNoiseLift b m _ _ ρ hY hstab
  have hYindex : PowerIndexSpec.powerIndex (Y.map (fun x => x.2.2)) = (m : ℕ) := by
    have h := hnorm.2.2.2
    rw [indexOfLift, mul_comm (m : ℕ)] at h
    exact Nat.eq_of_mul_eq_mul_left b.pos h
  have hG := supportGroupOfRepresentation hY
  change NoiseSymmetrySpec.fourierSupportGroup ρ =
    AddSubgroup.zmultiples (PowerIndexSpec.powerIndex (Y.map fun x => x.2.2) : ℤ) at hG
  rw [hYindex] at hG
  have hp := poweredMovingModel χ w m d β ρ hw
  have hl := markedLiftPower χ w ν ρ b m hG
  change PhaseModelSpec.liftMarkedPhase b Y =
    PhaseModelSpec.liftMarkedPhase (m * b) (Y.map (markPower m)) at hl
  rw [hp] at hl
  have ha : PhaseModelSpec.liftMarkedPhase b Y = PhaseModelSpec.phaseModelMarkedLaw a := hl
  refine ⟨⟨(primitivePowerLocalFactor χ w m hw).1, ?_, hnorm.1⟩, hp, ha, ?_⟩
  · simpa only [ρ', zpow_natCast] using zpowLawMemCircleNoise (m : ℤ) ρ hρ
  · unfold PhaseModelSpec.phaseModelLaw
    rw [← ha, liftMarkedPhaseObserved]
    exact hnorm.2.2.2

open private circleLaw_eq_of_moments from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.NoiseSymmetry
open private fourierMoment_haar_of_ne_zero from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PowerLift

private theorem haarOfSupportZero (ρ : ProbabilityMeasure Circle)
    (hG : NoiseSymmetrySpec.fourierSupportGroup ρ = ⊥) : ρ = circleHaar := by
  apply circleLaw_eq_of_moments
  intro k
  by_cases hk : k = 0
  · subst k
    simp [fourierMoment]
  · have hz : NoiseSpec.fourierMoment ρ k = 0 := by
      by_contra hn
      have hm : k ∈ NoiseSymmetrySpec.fourierSupportGroup ρ := AddSubgroup.subset_closure hn
      rw [hG] at hm
      exact hk (AddSubgroup.mem_bot.mp hm)
    exact hz.trans (fourierMoment_haar_of_ne_zero hk).symm

private theorem conditionalHaar (χ : ResidueSpec.ModelCharacter) (w : Phase) (x : ModelInput) :
    conditionalWord χ w circleHaar x = iid circleHaar := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [conditionalWord, ProbabilityMeasure.toMeasure_map]
  change (Measure.infinitePi (fun _ : ℤ => circleHaar.toMeasure)).map
    (fun v h => backgroundWord χ w x h * v h) = _
  rw [Measure.infinitePi_map_pi _ (fun h =>
    (show Measurable (fun v : Circle => backgroundWord χ w x h * v) from
      measurable_const.mul measurable_id))]
  change Measure.infinitePi _ = Measure.infinitePi (fun _ : ℤ => circleHaar.toMeasure)
  congr 1
  funext h
  exact (measurePreserving_mul_left (circleHaar : Measure Circle) (backgroundWord χ w x h)).map_eq

theorem normalizeFullNoisePrediction : normalizeFullNoisePredictionStatement := by
  intro b χ w d β ρ _ hρ
  let ν := PolynomialSpec.polynomialPhasePositionLaw d β
  let Y := PhaseModelSpec.poweredPhaseMarkedLaw χ w ν ρ
  have hYr := noiseRepresentationOfModel χ w ν ρ (Or.inr ⟨d, β, rfl⟩)
  have h := fullNoiseLift b _ _ ρ hYr hρ
  have hi := (PowerLift.indexZeroIidHaar _).mpr h
  rw [indexOfLift] at hi
  have hindex := (mul_eq_zero.mp hi).resolve_left b.ne_zero
  have hG := supportGroupOfRepresentation hYr
  rw [hindex, Nat.cast_zero] at hG
  have hbot : AddSubgroup.zmultiples (0 : ℤ) = ⊥ := by
    ext n
    rw [Int.mem_zmultiples_iff, zero_dvd_iff, AddSubgroup.mem_bot]
  have he := haarOfSupportZero ρ (hG.trans hbot)
  subst ρ
  let U := PolynomialSpec.unitIntervalUniform
  let I := iid circleHaar
  have hI : NoiseSpec.liftProcessLaw b I = I := by
    apply (PowerLift.indexZeroIidHaar _).mp
    rw [indexOfLift, (PowerLift.indexZeroIidHaar I).mpr rfl, mul_zero]
  let K : Kernel ModelInput PhaseModelSpec.MarkedPhaseSample :=
    ((Kernel.id : Kernel ModelInput ModelInput) ×ₖ Kernel.const ModelInput I.toMeasure).map
      (fun x => attachMarks x.1 x.2)
  have hK : ∀ x, K x = I.toMeasure.map (attachMarks x) := by
    intro x
    have hm : Measurable (fun y : ModelInput × Path Circle => attachMarks y.1 y.2) :=
      measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk measurable_snd)
    dsimp only [K]
    rw [Kernel.map_apply _ hm, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
      Measure.dirac_prod, Measure.map_map hm measurable_prodMk_left]
    rfl
  apply ProbabilityMeasure.toMeasure_injective
  change markedLiftKernel b ∘ₘ
    (PhaseModelSpec.poweredPhaseMarkedLaw χ w ν circleHaar).toMeasure =
      ResidueSpec.residueHaar.prod (U.toMeasure.prod I.toMeasure)
  rw [modelMeasure, Measure.comp_assoc]
  have hl :
      (markedLiftKernel b ∘ₖ modelKernel χ w circleHaar) =
        K := by
    ext x : 1
    rw [Kernel.comp_apply, modelKernelApply, markedLiftKernelAttach, conditionalHaar, hI, hK]
  rw [hl]
  have hm : Measurable (fun y : ModelInput × Path Circle => attachMarks y.1 y.2) :=
    measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk measurable_snd)
  dsimp only [K]
  rw [← Measure.map_comp _ _ hm, ← Measure.compProd_eq_comp_prod, Measure.compProd_const]
  let a : ModelInput × Path Circle ≃ᵐ
      ResidueSpec.ProfiniteInt × ((ℝ × Path Circle) × Path Circle) := MeasurableEquiv.prodAssoc
  have ha := measurePreserving_prodAssoc residueProbability.toMeasure ν.toMeasure I.toMeasure
  let s := Prod.map (id : ResidueSpec.ProfiniteInt → ResidueSpec.ProfiniteInt)
    (Prod.map (Prod.fst : ℝ × Path Circle → ℝ) (id : Path Circle → Path Circle))
  have hs : Measurable s := measurable_id.prodMap (measurable_fst.prodMap measurable_id)
  change Measure.map (s ∘ a) ((residueProbability.toMeasure.prod ν.toMeasure).prod I.toMeasure) = _
  have hmap : Measure.map a ((residueProbability.toMeasure.prod ν.toMeasure).prod I.toMeasure) =
      residueProbability.toMeasure.prod (ν.toMeasure.prod I.toMeasure) := ha.map_eq
  rw [← Measure.map_map hs a.measurable, hmap]
  change Measure.map (Prod.map id (Prod.map Prod.fst id)) _ = _
  rw [← Measure.map_prod_map _ _ measurable_id (measurable_fst.prodMap measurable_id),
    ← Measure.map_prod_map _ _ measurable_fst measurable_id, Measure.map_id, Measure.map_id]
  change ResidueSpec.residueHaar.prod ((ν.toMeasure.map Prod.fst).prod I.toMeasure) = _
  have hu : ν.toMeasure.map Prod.fst = U.toMeasure :=
    (ProbabilityMeasure.toMeasure_map _).symm.trans
      (congrArg ProbabilityMeasure.toMeasure (polynomialPhasePositionLaw_fst d β))
  rw [hu]

end Model

private theorem haarModelIndex :
    PowerIndexSpec.powerIndex (PhaseModelSpec.phaseModelLaw .haar) = 0 := by
  apply (PowerLift.indexZeroIidHaar _).mpr
  apply ProbabilityMeasure.toMeasure_injective
  unfold PhaseModelSpec.phaseModelLaw
  rw [ProbabilityMeasure.toMeasure_map]
  let H := ShiftLimits.ProcessSpec.iid ShiftLimits.ProcessSpec.circleHaar
  let U := PolynomialSpec.unitIntervalUniform
  change (ResidueSpec.residueHaar.prod (U.toMeasure.prod H.toMeasure)).map (fun x => x.2.2) =
    H.toMeasure
  change Measure.map (Prod.snd ∘ Prod.snd) _ = _
  rw [← Measure.map_map measurable_snd measurable_snd]
  simp

/-- The prime-data decision in the readout gives an admissible normalized model,
with its residue marginal and its intrinsic power index. -/
theorem normalizeReadPhasePrediction (f : Phase) (N : ℕ → Positive)
    (μ : ReadPhaseSpec.ResiduePhaseLaw)
    (hμ : ReadPhaseSpec.IsReadPhasePrediction f N μ) :
    ∃ a : PhaseModelSpec.PhaseModelData, PhaseModelSpec.IsAdmissiblePhaseModel a ∧
      μ = ReadPhaseSpec.residuePhaseMarginal (PhaseModelSpec.phaseModelMarkedLaw a) ∧
      PowerIndexSpec.powerIndex (PhaseModelSpec.phaseModelLaw a) =
        PhaseModelSpec.phaseModelRootOrder a := by
  rcases hμ with ⟨_, rfl⟩ | ⟨hne, data, ⟨ρ, hρ⟩, hdata, hμ⟩
  · exact ⟨.haar, trivial, rfl, haarModelIndex⟩
  let b := DecisionDataSpec.firstDecidedPower f N hne
  cases data with
  | fixed χ freq w t η =>
      change ρ = (⟨Measure.dirac 1, inferInstance⟩ : ProbabilityMeasure Circle) at hρ
      subst ρ
      obtain ⟨happrox, _, ⟨hw, _⟩, hη⟩ := hdata
      obtain ⟨hcut, _⟩ := happrox
      have hc : η ∈ ShiftSpec.cutoffClusterSet (PhaseModelSpec.fixedPhaseCentre w t) :=
        ⟨N, hcut, hη⟩
      obtain ⟨_, ha, hi⟩ := normalizeFixedPrediction b χ w t η hw hc
      exact ⟨.fixed b χ w t η, ha, hμ, hi⟩
  | moving χ freq w d β centre marks =>
      obtain ⟨_, _, _, hw, _, _, hm⟩ := hdata
      change DecisionDataSpec.IsDecisionResidualLaw marks ρ at hρ
      change μ = ReadPhaseSpec.residuePhaseMarginal (PhaseModelSpec.liftMarkedPhase b
        (PhaseModelSpec.poweredPhaseMarkedLaw χ w (PolynomialSpec.polynomialPhasePositionLaw d β) ρ)) at hμ
      rcases finiteNoiseStabilizer ρ with h | ⟨m, h, _, _⟩
      · have he := normalizeFullNoisePrediction b χ w d β ρ hw h
        exact ⟨.haar, trivial, hμ.trans (congrArg _ he), haarModelIndex⟩
      · have hclass : ρ ∈ NoiseSpec.circleNoise := by
          obtain ⟨κ, hκ, Q, J, hs, hQ, hJ, he⟩ := hρ
          obtain ⟨hIntensity, _⟩ := hm
          exact representedNoiseMemCircleNoise ρ
            ⟨marks.intensity, marks.jump, marks.rotation, κ, hκ, Q, J, hIntensity, hs, hQ, hJ, he⟩
        obtain ⟨ha, _, hl, hi⟩ := normalizeMovingPrediction b m χ w d β ρ hw hclass h
        exact ⟨_, ha, hμ.trans (congrArg _ hl), hi⟩

end
end ComplexShiftLimits

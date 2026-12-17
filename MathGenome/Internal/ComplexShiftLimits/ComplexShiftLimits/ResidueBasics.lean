import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueHaar
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ResidueBasics
import Mathlib.Probability.Distributions.Geometric

open Filter Set MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace ComplexShiftLimits.ResidueBasics

open ResidueBasicsSpec

private theorem translate_preserving (h : ℤ) :
    MeasurePreserving (translate h) residueHaar residueHaar := by
  have heq : translate h = fun z => diagonal h + z := by
    funext z
    exact add_comm z (diagonal h)
  rw [heq]
  exact ResidueHaar.translationInvariant (diagonal h)

theorem extendedValuationTail : extendedValuationTailStatement := by
  intro p h j
  let _ : NeZero (p.val ^ j) := ⟨pow_ne_zero _ p.property.ne_zero⟩
  let A : Set ProfiniteInt := {z | residue (p.val ^ j) z = 0}
  have hA : MeasurableSet A :=
    (OrdinaryV89.ProfiniteInt.continuous_residue (p.val ^ j)).measurable
      (measurableSet_singleton 0)
  have heq : {z | (j : WithTop ℤ) ≤ extendedValuation p (translate h z)} =
      translate h ⁻¹' A := by
    ext z
    exact leExtendedValuationIffResidueZero p (translate h z) j
  rw [heq, ← Measure.map_apply (translate_preserving h).measurable hA,
    (translate_preserving h).map_eq]
  simpa only [A, Nat.cast_pow] using
    OrdinaryV89.ProfiniteInt.haar_residue_mass (p.val ^ j) 0

theorem valuationsFinite : valuationsFiniteStatement := by
  apply ae_all_iff.2
  intro p
  apply ae_all_iff.2
  intro h
  rw [ae_iff]
  simp only [not_ne_iff]
  have hp : (1 : ℝ≥0∞) < p.val := by exact_mod_cast p.property.one_lt
  have hr : (p.val : ℝ≥0∞)⁻¹ < 1 := by
    simpa using (ENNReal.inv_lt_inv.mpr hp)
  have hl := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr
  apply le_antisymm _ bot_le
  refine le_of_tendsto_of_tendsto' tendsto_const_nhds hl (fun j => ?_)
  rw [← ENNReal.inv_pow, ← extendedValuationTail p h j]
  exact measure_mono fun z hz => by
    change extendedValuation p (translate h z) = ⊤ at hz
    simp [hz]

theorem valuationTail : valuationTailStatement := by
  intro p h j
  rw [← extendedValuationTail p h j]
  apply measure_congr
  filter_upwards [valuationsFinite] with z hz
  have hn : (translate h z) p ≠ 0 :=
    fun he => hz p h (extendedValuationAtZero p (translate h z) he)
  apply propext
  change j ≤ ResidueSpec.valuation p (translate h z) ↔
    (j : WithTop ℤ) ≤ ResidueSpec.extendedValuation p (translate h z)
  rw [extendedValuationOfNonzero p _ hn]
  exact_mod_cast Iff.rfl

private theorem local_valuation_measurable (p : Nat.Primes) :
    Measurable (fun x : OrdinaryV89.PrimeIntegers p => x.valuation) := by
  classical
  let insert : OrdinaryV89.PrimeIntegers p → ProfiniteInt := fun x => Pi.single p x
  have hm : Continuous insert := by
    apply continuous_pi
    intro q
    by_cases h : q = p
    · subst q
      simp only [insert, Pi.single_eq_same]
      exact continuous_id
    · simpa [insert, Pi.single_eq_of_ne h] using
        (continuous_const : Continuous (fun _ : OrdinaryV89.PrimeIntegers p =>
          (0 : OrdinaryV89.PrimeIntegers q)))
  simpa [Function.comp_def, valuation, ResidueSpec.valuation, insert] using
    (measurableValuation p).comp hm.measurable

theorem valuationsIndependent : valuationsIndependentStatement := by
  intro h
  exact ResidueHaar.coordinateLaws.1.comp
    (fun p (x : OrdinaryV89.PrimeIntegers p) => (x + diagonal h p).valuation)
    (fun p => (local_valuation_measurable p).comp (continuous_id.add continuous_const).measurable)

private theorem measurable_shifted_valuation (p : Nat.Primes) (h : ℤ) :
    Measurable (fun z => valuation p (translate h z)) :=
  (measurableValuation p).comp (translate_preserving h).measurable

private theorem valuation_mass (p : Nat.Primes) (h : ℤ) (n : ℕ) :
    (residueHaar.map (fun z => valuation p (translate h z))).real {n} =
      ((p.val : ℝ)⁻¹) ^ n * (1 - (p.val : ℝ)⁻¹) := by
  let V : ProfiniteInt → ℕ := fun z => valuation p (translate h z)
  let A (j : ℕ) : Set ProfiniteInt := {z | j ≤ V z}
  have hA (j : ℕ) : MeasurableSet (A j) :=
    measurable_shifted_valuation p h (measurableSet_Ici : MeasurableSet (Ici j))
  have htail (j : ℕ) : residueHaar.real (A j) = ((p.val : ℝ)⁻¹) ^ j := by
    rw [measureReal_def]
    change (residueHaar {z | j ≤ valuation p (translate h z)}).toReal = _
    rw [valuationTail p h j, ENNReal.toReal_inv, ENNReal.toReal_pow,
      ENNReal.toReal_natCast, inv_pow]
  have heq : V ⁻¹' {n} = A n \ A (n + 1) := by
    ext z
    change V z = n ↔ n ≤ V z ∧ ¬ n + 1 ≤ V z
    omega
  change (residueHaar.map V).real {n} = _
  rw [measureReal_def, Measure.map_apply (measurable_shifted_valuation p h)
    (measurableSet_singleton n), heq, ← measureReal_def,
    measureReal_sdiff (show A (n + 1) ⊆ A n from fun _ hz => n.le_succ.trans hz)
      (hA (n + 1)), htail, htail, pow_succ]
  ring

private noncomputable def success (p : Nat.Primes) : unitInterval :=
  ⟨1 - (p.val : ℝ)⁻¹, by
    have hp : (1 : ℝ) < p.val := by exact_mod_cast p.property.one_lt
    have hi : (p.val : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp
    have hn : 0 ≤ (p.val : ℝ)⁻¹ := by positivity
    exact ⟨by linarith, by linarith⟩⟩

private theorem success_ne_zero (p : Nat.Primes) : success p ≠ 0 := by
  have hp : (1 : ℝ) < p.val := by exact_mod_cast p.property.one_lt
  have hi : (p.val : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp
  intro he
  have he' : 1 - (p.val : ℝ)⁻¹ = 0 := congrArg Subtype.val he
  linarith

private theorem valuation_geometric (p : Nat.Primes) (h : ℤ) :
    residueHaar.map (fun z => valuation p (translate h z)) = geometricMeasure (success p) := by
  let V : ProfiniteInt → ℕ := fun z => valuation p (translate h z)
  have : IsProbabilityMeasure (residueHaar.map V) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_shifted_valuation p h).aemeasurable).2
      inferInstance
  apply Measure.ext_of_singleton
  intro n
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top (residueHaar.map V) _)
    (measure_ne_top (geometricMeasure (success p)) _)).1
  change (residueHaar.map V).real {n} = (geometricMeasure (success p)).real {n}
  rw [valuation_mass p h n, geometricMeasure_real_singleton (success_ne_zero p)]
  simp [success]

theorem valuationMoments : valuationMomentsStatement := by
  intro p h
  let V : ProfiniteInt → ℕ := fun z => valuation p (translate h z)
  let N : ℕ → ℝ := fun n => n
  let q : ℝ := (p.val : ℝ)⁻¹
  let ν := geometricMeasure (success p)
  have hm : MeasurePreserving V residueHaar ν :=
    ⟨measurable_shifted_valuation p h, valuation_geometric p h⟩
  have hN : Measurable N := measurable_of_countable _
  have hN2 : Measurable (fun n => N n ^ 2) := hN.pow_const _
  have hp : (1 : ℝ) < p.val := by exact_mod_cast p.property.one_lt
  have hq : ‖q‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ q)]
    exact inv_lt_one_of_one_lt₀ hp
  have hc : (success p : ℝ) = 1 - q := rfl
  have h1 : HasSum (fun n : ℕ => q ^ n * (1 - q) * N n)
      (q / (1 - q) ^ 2 * (1 - q)) := by
    convert (hasSum_coe_mul_geometric_of_norm_lt_one hq).mul_right (1 - q) using 1
    ext n
    dsimp [N]
    ring
  have h2 : HasSum (fun n : ℕ => q ^ n * (1 - q) * N n ^ 2)
      (q * (1 + q) / (1 - q) ^ 3 * (1 - q)) := by
    convert (hasSum_sq_mul_geometric_of_norm_lt_one hq).mul_right (1 - q) using 1
    ext n
    dsimp [N]
    ring
  have hL2 : MemLp N 2 ν := by
    apply (memLp_two_iff_integrable_sq hN.aestronglyMeasurable).2
    apply (integrable_geometricMeasure_iff (success_ne_zero p)).2
    simpa only [hc, sub_sub_cancel, Real.norm_of_nonneg (sq_nonneg _)] using h2.summable
  have hmean : (∫ n, N n ∂ν) = q / (1 - q) ^ 2 * (1 - q) := by
    rw [integral_geometricMeasure (success_ne_zero p)]
    simpa only [hc, sub_sub_cancel, smul_eq_mul] using h1.tsum_eq
  have hsecond : (∫ n, N n ^ 2 ∂ν) = q * (1 + q) / (1 - q) ^ 3 * (1 - q) := by
    rw [integral_geometricMeasure (success_ne_zero p)]
    simpa only [hc, sub_sub_cancel, smul_eq_mul] using h2.tsum_eq
  change MemLp (N ∘ V) 2 residueHaar ∧
    (∫ z, N (V z) ∂residueHaar) = valuationMean p ∧
    variance (fun z => N (V z)) residueHaar = _
  refine ⟨hL2.comp_measurePreserving hm, ?_, ?_⟩
  · rw [← integral_map hm.aemeasurable hN.aestronglyMeasurable, hm.map_eq, hmean]
    dsimp [q, valuationMean, ResidueSpec.valuationMean]
    field_simp
  · rw [hm.variance_fun_comp hN.aemeasurable, variance_eq_sub hL2, hmean]
    change (∫ n, N n ^ 2 ∂ν) - _ = _
    rw [hsecond]
    dsimp [q]
    field_simp
    ring

end ComplexShiftLimits.ResidueBasics

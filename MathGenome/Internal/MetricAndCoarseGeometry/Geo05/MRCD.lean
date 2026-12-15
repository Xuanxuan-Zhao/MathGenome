import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MCheeger
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MWMetric
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MEntropy
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Segments
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MRCD
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! The compact weak CD and RCD conditions used in D03.08. -/

open MeasureTheory unitInterval
open scoped ENNReal

namespace Geo05

universe u

section Entropy

variable {X : Type u} [MeasurableSpace X]
/-- The relative entropy of a probability measure with respect to a reference probability. -/
noncomputable def relativeEntropy (μ m : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure m] : EReal := by
  classical
  exact
    if entropySingularPart μ m = 0 then
      let ρ := entropyDensity μ m
      let f := fun x => ρ x * Real.log (ρ x)
      ((∫⁻ x, ENNReal.ofReal (f x) ∂m) : EReal) -
        ((∫⁻ x, ENNReal.ofReal (-f x) ∂m) : EReal)
    else ⊤

/-- The negative part of the entropy integrand is bounded by one. -/
theorem relativeEntropy_negativePart_lt_top (μ m : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure m] :
    (∫⁻ x, ENNReal.ofReal (-(entropyDensity μ m x * Real.log (entropyDensity μ m x))) ∂m) <
      ⊤ := by
  calc
    _ ≤ ∫⁻ _ : X, (1 : ℝ≥0∞) ∂m := by
      apply lintegral_mono
      intro x
      have hρ := entropyDensity_nonneg μ m x
      have hlog := Real.self_sub_one_le_mul_log hρ
      simpa using ENNReal.ofReal_le_ofReal (show
        -(entropyDensity μ m x * Real.log (entropyDensity μ m x)) ≤ 1 by linarith)
    _ = 1 := by rw [lintegral_one, measure_univ]
    _ < ⊤ := ENNReal.one_lt_top

variable (μ m : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure m]

/-- A nonzero singular component has infinite entropy. -/
theorem relativeEntropy_of_singular (h : entropySingularPart μ m ≠ 0) :
    relativeEntropy μ m = ⊤ := by
  simp [relativeEntropy, h]

/-- Relative entropy never takes the value `-∞`. -/
theorem relativeEntropy_ne_bot : relativeEntropy μ m ≠ ⊥ := by
  by_cases h : entropySingularPart μ m = 0
  · let f := fun x => entropyDensity μ m x * Real.log (entropyDensity μ m x)
    rw [relativeEntropy, ite_eq_left h]
    change (((∫⁻ x, ENNReal.ofReal (f x) ∂m) : EReal) -
      ((∫⁻ x, ENNReal.ofReal (-f x) ∂m) : EReal)) ≠ ⊥
    rw [← EReal.coe_ennreal_toReal (relativeEntropy_negativePart_lt_top μ m).ne]
    by_cases hpos : (∫⁻ x, ENNReal.ofReal (f x) ∂m) = ⊤
    · rw [hpos, EReal.coe_ennreal_top, EReal.top_sub_coe]
      exact top_ne_bot
    · rw [← EReal.coe_ennreal_toReal hpos, ← EReal.coe_sub]
      exact EReal.coe_ne_bot _
  · rw [relativeEntropy_of_singular μ m h]
    exact top_ne_bot

/-- On absolutely continuous laws with integrable entropy density, the extended
integral agrees with the real integral. -/
theorem relativeEntropy_eq_integral (h : μ ≪ m)
    (hf : Integrable (fun x => entropyDensity μ m x * Real.log (entropyDensity μ m x)) m) :
    relativeEntropy μ m =
      (((∫ x, entropyDensity μ m x * Real.log (entropyDensity μ m x) ∂m) : ℝ) : EReal) := by
  have hs : entropySingularPart μ m = 0 := Measure.singularPart_eq_zero_of_ac h
  rw [relativeEntropy, ite_eq_left hs, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf,
    EReal.coe_sub, EReal.coe_ennreal_toReal hf.lintegral_lt_top.ne,
    EReal.coe_ennreal_toReal (relativeEntropy_negativePart_lt_top μ m).ne]

end Entropy

section Curvature

variable {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X]

/-- The weak CD condition on a compact geodesic space with full support.
Each pair of finite-entropy endpoints has a single Wasserstein geodesic
satisfying the entropy bound at every time. -/
noncomputable def WeakCD [Nonempty X] (m : Measure X) [IsProbabilityMeasure m]
    (K : ℝ) : Prop :=
  Geodesic X ∧ m.support = Set.univ ∧
    ∀ μ₀ μ₁ : ProbabilityMeasure X,
      relativeEntropy μ₀.toMeasure m < ⊤ → relativeEntropy μ₁.toMeasure m < ⊤ →
      ∃ μ : I → ProbabilityMeasure X,
        μ 0 = μ₀ ∧ μ 1 = μ₁ ∧
        (∀ s t : I, W2 (μ s) (μ t) = |(s : ℝ) - (t : ℝ)| * W2 μ₀ μ₁) ∧
        ∀ t : I, relativeEntropy (μ t).toMeasure m ≤
          (((1 - (t : ℝ)) * (relativeEntropy μ₀.toMeasure m).toReal +
            (t : ℝ) * (relativeEntropy μ₁.toMeasure m).toReal -
            (K / 2) * (t : ℝ) * (1 - (t : ℝ)) * (W2 μ₀ μ₁) ^ 2 : ℝ) : EReal)

/-- The weak CD condition with quadratic Cheeger energy. -/
noncomputable def RCD [Nonempty X] (m : Measure X) [IsProbabilityMeasure m]
    (K : ℝ) : Prop :=
  WeakCD m K ∧ CheegerQuadratic m

end Curvature

end Geo05

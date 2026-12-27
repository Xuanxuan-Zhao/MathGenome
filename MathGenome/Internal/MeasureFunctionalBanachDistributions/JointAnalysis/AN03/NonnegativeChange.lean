import Mathlib.MeasureTheory.Measure.WithDensity

open MeasureTheory
open scoped ENNReal

namespace JointAnalysis.AN03.NonnegativeChange

variable {X : Type*} [MeasurableSpace X] (μ ν : Measure X) (w : X → ℝ≥0∞)

theorem eq_withDensity (_hw : Measurable w)
    (h : ∀ E : Set X, MeasurableSet E → ν E = ∫⁻ x in E, w x ∂μ) :
    ν = μ.withDensity w := by
  apply Measure.ext
  intro E hE
  rw [h E hE, withDensity_apply w hE]

theorem lintegral_change (hw : Measurable w)
    (h : ∀ E : Set X, MeasurableSet E → ν E = ∫⁻ x in E, w x ∂μ)
    (f : X → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x ∂ν) = ∫⁻ x, f x * w x ∂μ := by
  rw [eq_withDensity μ ν w hw h, lintegral_withDensity_eq_lintegral_mul μ hw hf]
  simp only [Pi.mul_apply, mul_comm]

theorem ae_zero_on_null (hw : Measurable w)
    (h : ∀ E : Set X, MeasurableSet E → ν E = ∫⁻ x in E, w x ∂μ)
    (A : Set X) (hA : MeasurableSet A) (hν : ν A = 0) :
    w =ᵐ[μ.restrict A] 0 :=
  (lintegral_eq_zero_iff hw).mp ((h A hA).symm.trans hν)

end JointAnalysis.AN03.NonnegativeChange

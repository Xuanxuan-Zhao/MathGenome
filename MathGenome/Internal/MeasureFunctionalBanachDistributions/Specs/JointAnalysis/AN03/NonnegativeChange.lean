import Mathlib.MeasureTheory.Measure.WithDensity

open MeasureTheory
open scoped ENNReal
universe u

namespace Specs.JointAnalysis.AN03.NonnegativeChange

def eq_withDensity : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (μ ν : Measure X) (w : X → ℝ≥0∞),
    Measurable w →
    (∀ E : Set X, MeasurableSet E → ν E = ∫⁻ x in E, w x ∂μ) →
    ν = μ.withDensity w

def lintegral_change : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (μ ν : Measure X) (w : X → ℝ≥0∞),
    Measurable w →
    (∀ E : Set X, MeasurableSet E → ν E = ∫⁻ x in E, w x ∂μ) →
    ∀ f : X → ℝ≥0∞, Measurable f →
      (∫⁻ x, f x ∂ν) = ∫⁻ x, f x * w x ∂μ

def ae_zero_on_null : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (μ ν : Measure X) (w : X → ℝ≥0∞),
    Measurable w →
    (∀ E : Set X, MeasurableSet E → ν E = ∫⁻ x in E, w x ∂μ) →
    ∀ A : Set X, MeasurableSet A → ν A = 0 → w =ᵐ[μ.restrict A] 0

end Specs.JointAnalysis.AN03.NonnegativeChange

import Mathlib.Analysis.Convex.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

open MeasureTheory

namespace OrdinaryV89.ApCondJensen.Specs

/-- Conditional Jensen for any real interval, with arbitrary endpoint inclusion.
The function is real-valued and convex on the interval. -/
def ConditionalJensen : Prop :=
  ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (m : MeasurableSpace Ω), m ≤ mΩ →
    ∀ {s : Set ℝ} {φ : ℝ → ℝ} {X : Ω → ℝ},
    ConvexOn ℝ s φ → (∀ᵐ x ∂μ, X x ∈ s) → Integrable X μ →
    Integrable (φ ∘ X) μ →
    ∀ᵐ x ∂μ, μ[X | m] x ∈ s ∧ φ (μ[X | m] x) ≤ μ[φ ∘ X | m] x

end OrdinaryV89.ApCondJensen.Specs

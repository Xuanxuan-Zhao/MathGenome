import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.D02_01

open MeasureTheory
universe u

namespace Specs.JointAnalysis.AN03.LocalRepresentation

/-- Real representation in the forward direction of AN03-D02-06. -/
def representation : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X), D02_01.localizableValue μ →
    ∀ Λ : Lp ℝ 1 μ →L[ℝ] ℝ, ∃ g : X → ℝ, Measurable g ∧
      (∀ x, |g x| ≤ ‖Λ‖) ∧ ∀ f : Lp ℝ 1 μ,
        Integrable (fun x => f x * g x) μ ∧ Λ f = ∫ x, f x * g x ∂μ

end Specs.JointAnalysis.AN03.LocalRepresentation

import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KPrediction

set_option autoImplicit false

namespace Geo05.BadScalesSpec

universe u

/-- A failed hinge of total leg length strictly below the scale, with the
designated point equal to either outer endpoint. -/
def HasFailureAt {X : Type u} [MetricSpace X] (p : X) (scale : ℝ) : Prop :=
  ∃ (x a b : X) (h : PredictionSpec.Hinge x a b),
    (a = p ∨ b = p) ∧ PredictionSpec.totalLength h < scale ∧
      PredictionSpec.FailsComparison h

/-- Local exclusion of sufficiently short failures and the extension step
in contrapositive form exclude all failed hinges by completeness. -/
def allHingesSatisfyComparison : Prop :=
  ∀ {X : Type u} [MetricSpace X] [CompleteSpace X],
    (∀ p : X, ∃ ε : ℝ, 0 < ε ∧ ∀ q ∈ Metric.ball p ε, ¬ HasFailureAt q ε) →
    (∀ (p : X) (ℓ : ℝ), 0 < ℓ → HasFailureAt p ℓ →
      ∃ q ∈ Metric.ball p ℓ, HasFailureAt q (2 * ℓ / 3)) →
    ∀ (x a b : X) (h : PredictionSpec.Hinge x a b), PredictionSpec.SatisfiesComparison h

end Geo05.BadScalesSpec

import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KShortHinges

set_option autoImplicit false

namespace Geo05.HingeExtensionSpec

open PredictionSpec

universe u

/-- Short-hinge comparison near an endpoint extends to all hinges at that
endpoint with total leg length less than the given radius. -/
def extension : Prop :=
  ∀ {X : Type u} [MetricSpace X], SegmentSpec.Geodesic X →
    ComparisonSpec.locallyCBB 0 X →
    ∀ (p : X) (ell : ℝ), 0 < ell →
    (∀ {x a b : X} (H : Hinge x a b),
      (a ∈ Metric.ball p ell ∨ b ∈ Metric.ball p ell) →
      totalLength H < 2 * ell / 3 → SatisfiesComparison H) →
    ∀ {x a b : X} (H : Hinge x a b), (a = p ∨ b = p) →
      totalLength H < ell → SatisfiesComparison H

end Geo05.HingeExtensionSpec

import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KPrediction
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KComparison

set_option autoImplicit false

namespace Geo05.ShortHingeSpec

universe u

/-- A uniform short-hinge comparison radius for endpoints near any chosen point. -/
def exists_radius : Prop :=
  ∀ {X : Type u} [MetricSpace X], ComparisonSpec.locallyCBB 0 X →
    ∀ o : X, ∃ ε : ℝ, 0 < ε ∧
      ∀ {x p q : X} (h : PredictionSpec.Hinge x p q),
        (p ∈ Metric.ball o ε ∨ q ∈ Metric.ball o ε) →
        PredictionSpec.totalLength h < ε →
        PredictionSpec.SatisfiesComparison h

/-- For positive legs, the opposite-length and angle formulations agree. -/
def comparison_iff_angle_le : Prop :=
  ∀ {X : Type u} [MetricSpace X] {x p q : X}, ComparisonSpec.locallyCBB 0 X →
    ∀ (h : PredictionSpec.Hinge x p q) (hp : 0 < dist x p) (hq : 0 < dist x q),
      PredictionSpec.SatisfiesComparison h ↔
        Specs.Geo05.KModels.comparisonAngleValue 0 (dist x p) (dist x q) (dist p q) ≤
          GermSpec.germAngle 0
            (GermSpec.GermRepresentative.toGerm ⟨p, hp, h.left⟩)
            (GermSpec.GermRepresentative.toGerm ⟨q, hq, h.right⟩)

end Geo05.ShortHingeSpec

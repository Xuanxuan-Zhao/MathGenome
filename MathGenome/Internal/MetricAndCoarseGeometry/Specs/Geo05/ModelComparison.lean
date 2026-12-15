import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Actions
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Coarse
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Segments

namespace Geo05.ModelComparisonSpec

open SegmentSpec (Geodesic)
open Specs.Geo05 (HasOrbitHypotheses IsQuasiIsometry)

universe u v w

/-- Two geodesic spaces with isometric actions of the same group are
quasi-isometric when each action has a net orbit with finite bounded
displacement sets at its basepoint. -/
def exists_quasiIsometry_of_orbitHypotheses : Prop :=
  ∀ {G : Type u} {X : Type v} {Y : Type w}
    [Group G] [MetricSpace X] [MetricSpace Y]
    [MulAction G X] [IsIsometricSMul G X]
    [MulAction G Y] [IsIsometricSMul G Y]
    (oX : X) (oY : Y), Geodesic X → Geodesic Y →
    HasOrbitHypotheses G oX → HasOrbitHypotheses G oY →
    ∃ f : X → Y, IsQuasiIsometry f

end Geo05.ModelComparisonSpec

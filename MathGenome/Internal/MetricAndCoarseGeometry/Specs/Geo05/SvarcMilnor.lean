import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Actions
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Coarse
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Segments
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Words

namespace Geo05.SvarcMilnorSpec

open SegmentSpec (Geodesic)
open Specs.Geo05 (IsGeometricAction IsQuasiIsometry wordNormedGroup)

universe u v w

/-- A geometric action on a nonempty proper geodesic metric space gives finite
generation and a quasi-isometry at each basepoint for every finite generating set. -/
def svarcMilnor : Prop :=
  ∀ {G : Type u} {X : Type v}
    [Group G] [MetricSpace X] [ProperSpace X] [Nonempty X]
    [MulAction G X] [IsIsometricSMul G X],
    Geodesic X → IsGeometricAction G X →
    Group.FG G ∧
      ∀ (o : X) {S : Set G}, S.Finite → ∀ hS : Subgroup.closure S = ⊤,
        letI : NormedGroup G := wordNormedGroup hS
        IsQuasiIsometry (fun g : G => g • o)

/-- Two nonempty proper geodesic metric spaces on which the same group acts
geometrically are quasi-isometric. -/
def exists_quasiIsometry_of_geometricActions : Prop :=
  ∀ {G : Type u} {X : Type v} {Y : Type w} [Group G]
    [MetricSpace X] [ProperSpace X] [Nonempty X] [MulAction G X] [IsIsometricSMul G X]
    [MetricSpace Y] [ProperSpace Y] [Nonempty Y] [MulAction G Y] [IsIsometricSMul G Y],
    Geodesic X → Geodesic Y → IsGeometricAction G X → IsGeometricAction G Y →
    ∃ f : X → Y, IsQuasiIsometry f

end Geo05.SvarcMilnorSpec

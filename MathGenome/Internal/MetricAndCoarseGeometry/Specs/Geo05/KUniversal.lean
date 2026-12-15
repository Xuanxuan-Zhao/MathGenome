import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KLocalTopology
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.CoveringClassification

/-! The topological universal cover used in C04.05. -/

set_option autoImplicit false

namespace Geo05.KUniversalSpec

open P202Specs.Topology

universe u v

/-- The endpoint projection of the trivial-subgroup cover is a surjective
covering map with simply connected total space and the pointed lifting property. -/
def universalCover : Prop :=
  ∀ {Y : Type u} [MetricSpace Y] [ConnectedSpace Y],
    Specs.Geo05.Intrinsic.lengthSpaceValue Y → LocalUpperSpec.locallyCATZero Y →
    ∀ y : Y,
    let H : Subgroup (Pi1 Y y) := ⊥
    IsCoveringMap (SubgroupCover.endpoint H) ∧
      Function.Surjective (SubgroupCover.endpoint H) ∧
      SubgroupCover.endpoint H (SubgroupCover.basepoint H) = y ∧
      SimplyConnectedSpace (SubgroupCover y H) ∧
      ∀ (E : Type v) [TopologicalSpace E] [ConnectedSpace E] (e : E)
        (p : PointedMap E Y e y),
        IsCoveringMap p.map → Function.Surjective p.map →
        ∃! L : C(SubgroupCover y H, E),
          (∀ x, p.map (L x) = SubgroupCover.endpoint H x) ∧
          L (SubgroupCover.basepoint H) = e

end Geo05.KUniversalSpec

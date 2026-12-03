import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.CellStructures
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.FundamentalGroupoid

open P202.Cellular P202Specs.Topology

universe u

namespace KTheoryFoundations.TopologyPointedCWDominanceSpec

/-- A space pointedly dominated by a CW complex at a vertex has pointed CW
homotopy type, with the new marked point also a vertex. -/
def pointedCWDominance : Prop :=
  ∀ (Z : Type u) [TopologicalSpace Z] (z : Z),
    (∃ (W : Type u) (t : TopologicalSpace W) (c : @CWStructure W t) (w : W),
      letI : TopologicalSpace W := t
      letI : CWStructure W := c
      (∃ b : Cell W 0, w ∈ openCell W 0 b) ∧
        ∃ (f : PointedMap Z W z w) (g : PointedMap W Z w z),
          Nonempty ((g.comp f).BasedHomotopy (PointedMap.id z))) →
    ∃ (Y : Type u) (t : TopologicalSpace Y) (c : @CWStructure Y t) (y : Y),
      letI : TopologicalSpace Y := t
      letI : CWStructure Y := c
      (∃ b : Cell Y 0, y ∈ openCell Y 0 b) ∧
        Nonempty (PointedHomotopyEquivalence Z Y z y)

end KTheoryFoundations.TopologyPointedCWDominanceSpec

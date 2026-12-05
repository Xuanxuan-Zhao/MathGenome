import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.CellStructures
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.SubgroupCoverConstruction
import Mathlib.Topology.Connected.LocallyPathConnected

namespace Top03Specs.CWCoveringHypotheses

open P202.Cellular P202Specs.Topology
universe u

/-- The local covering hypotheses hold without a connectedness assumption. -/
def localCoveringConditions : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [CWStructure X],
    LocallyPathConnectedSpace X ∧ SemilocallySimplyConnected X

/-- Open neighborhoods have path-connected open refinements whose based loops
contract in the ambient CW complex. -/
def coveringNeighborhoodBasis : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [CWStructure X] (x : X) (W : Set X),
    IsOpen W → x ∈ W →
      ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ W ∧ IsPathConnected U ∧
        ∀ a : SourcePath x x, (∀ t, a t ∈ U) → loopClass a = 1

/-- Pairwise path connectedness also expresses the empty-space case. -/
def joinedOfPreconnected : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [CWStructure X] [PreconnectedSpace X]
    (x y : X), Joined x y

end Top03Specs.CWCoveringHypotheses

import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KLocalUpper
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Connected.LocallyPathConnected
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.SubgroupCoverConstruction

/-! Local topological consequences of intrinsic CAT(0) in a length space. -/

set_option autoImplicit false

open scoped Topology

namespace Geo05.LocalTopologySpec

universe u

/-- Each neighborhood contains an open, contractible, path-connected neighborhood
with the topology inherited from the ambient space. -/
def contractibleNeighborhoodBasis : Prop :=
  ∀ {X : Type u} [MetricSpace X], Specs.Geo05.Intrinsic.lengthSpaceValue X →
    LocalUpperSpec.locallyCATZero X →
    ∀ (x : X) (V : Set X), V ∈ 𝓝 x →
      ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ V ∧ ContractibleSpace U ∧ IsPathConnected U

def locallyPathConnectedSpace : Prop :=
  ∀ {X : Type u} [MetricSpace X], Specs.Geo05.Intrinsic.lengthSpaceValue X →
    LocalUpperSpec.locallyCATZero X → LocallyPathConnectedSpace X

def semilocallySimplyConnected : Prop :=
  ∀ {X : Type u} [MetricSpace X], Specs.Geo05.Intrinsic.lengthSpaceValue X →
    LocalUpperSpec.locallyCATZero X → P202Specs.Topology.SemilocallySimplyConnected X

def pathConnectedSpace : Prop :=
  ∀ {X : Type u} [MetricSpace X] [ConnectedSpace X], Specs.Geo05.Intrinsic.lengthSpaceValue X →
    LocalUpperSpec.locallyCATZero X → PathConnectedSpace X

end Geo05.LocalTopologySpec

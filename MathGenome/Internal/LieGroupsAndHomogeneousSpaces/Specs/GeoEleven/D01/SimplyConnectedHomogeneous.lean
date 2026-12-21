import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Topology.Algebra.Group.Quotient

open Set
open scoped ContDiff Manifold

namespace Specs.GeoEleven.SimplyConnectedHomogeneous

/-- The space of left cosets of a connected closed subgroup of a simply
connected real Lie group is simply connected. -/
def simplyConnectedSpace_cosetType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G]
    [LieGroup 𝓘(ℝ, E) ∞ G] [SimplyConnectedSpace G]
    (H : Subgroup G) [ConnectedSpace H], IsClosed (H : Set G) →
    SimplyConnectedSpace (G ⧸ H)

end Specs.GeoEleven.SimplyConnectedHomogeneous

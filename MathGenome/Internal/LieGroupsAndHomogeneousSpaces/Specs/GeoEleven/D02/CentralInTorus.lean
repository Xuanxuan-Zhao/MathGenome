import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.TorusDefs

open scoped ContDiff Manifold

namespace Specs.GeoEleven.CentralInTorus

/-- The whole center of a compact connected real Lie group lies in every maximal torus. -/
def center_le_maximalTorusType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [CompactSpace G] [ConnectedSpace G]
    (T : Subgroup G), TorusDefs.IsMaximalTorusValue T → Subgroup.center G ≤ T

end Specs.GeoEleven.CentralInTorus

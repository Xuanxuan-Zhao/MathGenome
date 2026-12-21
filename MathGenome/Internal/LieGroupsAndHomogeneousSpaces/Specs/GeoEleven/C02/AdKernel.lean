import Mathlib.GroupTheory.Subgroup.Center
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.Adjoint

open scoped ContDiff Manifold

namespace Specs.GeoEleven.AdKernel

/-- The kernel of the adjoint homomorphism of a connected Lie group is its center.
The adjoint homomorphism is specified by its underlying differentials of conjugation. -/
def ker_eq_centerType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [ConnectedSpace G]
    (A : G →* (E →L[ℝ] E)ˣ),
    (∀ g, (A g : E →L[ℝ] E) = Adjoint.adjointLinearValue g) →
    A.ker = Subgroup.center G

end Specs.GeoEleven.AdKernel

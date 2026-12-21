import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.TangentLie
import Mathlib.Algebra.Lie.Abelian
import Mathlib.GroupTheory.Commutator.Basic

open scoped ContDiff Manifold

namespace Specs.GeoEleven.CompactPerfect

/-- A compact connected real Lie group with centerless tangent Lie algebra
equals its abstract commutator subgroup. -/
def commutator_eq_top_of_centerlessType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [CompactSpace G] [ConnectedSpace G],
    letI := TangentLie.tangentLieRingValue (E := E) (G := G)
    letI := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
    LieAlgebra.center ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) = ⊥ →
      commutator G = ⊤

end Specs.GeoEleven.CompactPerfect

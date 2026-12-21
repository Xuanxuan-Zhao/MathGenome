import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.TangentLie
import Mathlib.Algebra.Lie.Solvable

open scoped ContDiff Manifold

namespace Specs.GeoEleven.D02.DiscreteCenter

open Specs.GeoEleven.TangentLie

/-- The center of a connected Lie group with semisimple Lie algebra is closed and discrete. -/
def center_closed_discreteType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [ConnectedSpace G],
    letI := tangentLieRingValue (E := E) (G := G)
    letI := tangentLieAlgebraValue (E := E) (G := G)
    LieAlgebra.radical ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) = ⊥ →
      IsClosed (Subgroup.center G : Set G) ∧ DiscreteTopology (Subgroup.center G)

/-- Every subgroup contained in that center is closed in the ambient group and discrete. -/
def subgroup_closed_discreteType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [ConnectedSpace G],
    letI := tangentLieRingValue (E := E) (G := G)
    letI := tangentLieAlgebraValue (E := E) (G := G)
    LieAlgebra.radical ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) = ⊥ →
      ∀ H : Subgroup G, H ≤ Subgroup.center G → IsClosed (H : Set G) ∧ DiscreteTopology H

end Specs.GeoEleven.D02.DiscreteCenter

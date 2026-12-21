import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.Exponential
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.Adjoint
import Mathlib.Algebra.Lie.Subalgebra

open scoped ContDiff Manifold

namespace Specs.GeoEleven.ClosedDirections

set_option linter.overlappingInstances false

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace E G]

/-- Directions whose entire one-parameter subgroup lies in the given subgroup. -/
def directionsValue (H : Subgroup G) : Set (GroupLieAlgebra 𝓘(ℝ, E) G) :=
  { X | ∀ t : ℝ, Exponential.expValue (E := E) (t • X) ∈ H }

set_option linter.checkUnivs false in
def directionsType.{u,v} :=
  ∀ {E : Type u} {G : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G],
    Subgroup G → Set (GroupLieAlgebra 𝓘(ℝ, E) G)

/-- The exponential directions of a closed subgroup form a closed Lie subalgebra. -/
def exists_closedLieSubalgebraType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    letI := TangentLie.tangentLieRingValue (E := E) (G := G)
    letI := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
    ∀ (H : Subgroup G), IsClosed (H : Set G) →
      ∃ L : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, E) G), (L : Set (GroupLieAlgebra 𝓘(ℝ, E) G)) = directionsValue H ∧ IsClosed (L : Set (GroupLieAlgebra 𝓘(ℝ, E) G))

/-- The adjoint action of each element of the subgroup preserves its directions. -/
def adjoint_mem_directionsType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    ∀ (H : Subgroup G) (h : G), h ∈ H →
      ∀ X : (GroupLieAlgebra 𝓘(ℝ, E) G), X ∈ directionsValue H →
        (show (GroupLieAlgebra 𝓘(ℝ, E) G) from Adjoint.adjointLinearValue (E := E) h X) ∈ directionsValue H

end Specs.GeoEleven.ClosedDirections

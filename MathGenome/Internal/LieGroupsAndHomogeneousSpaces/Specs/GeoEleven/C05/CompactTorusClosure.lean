import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.ClosedDirections
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.TorusDefs
import Mathlib.Topology.Algebra.Group.Subgroup

open scoped ContDiff Manifold

namespace Specs.GeoEleven.CompactTorusClosure

local notation "𝔤[" E "," G "]" => GroupLieAlgebra 𝓘(ℝ, E) G
local notation "exp" => Exponential.expValue

/-- A connected abelian subgroup of a compact group has torus closure. -/
def isTorus_topologicalClosureType : Prop :=
  ∀ {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
    [IsTopologicalGroup G] [CompactSpace G] (H : Subgroup G),
    IsConnected (H : Set G) → (∀ x y : H, x * y = y * x) →
    TorusDefs.IsTorusValue H.topologicalClosure

/-- Commuting Lie algebra elements exponentiate additively. -/
def exp_add_of_lie_eq_zeroType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    letI := TangentLie.tangentLieRingValue (E := E) (G := G)
    letI := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
    ∀ X Y : 𝔤[E, G], ⁅X, Y⁆ = 0 → exp (X + Y) = exp X * exp Y

/-- The exponential image of an abelian Lie subalgebra is a connected
abelian subgroup with the subspace topology. -/
def exists_expSubgroupType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    letI := TangentLie.tangentLieRingValue (E := E) (G := G)
    letI := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
    ∀ A : LieSubalgebra ℝ (𝔤[E, G]), (∀ X ∈ A, ∀ Y ∈ A, ⁅X, Y⁆ = 0) →
    ∃ H : Subgroup G, (H : Set G) = exp '' (A : Set (𝔤[E, G])) ∧
      IsConnected (H : Set G) ∧ ∀ x y : H, x * y = y * x

/-- A torus is the exponential image of its abelian Lie algebra, identified
inside the ambient algebra by its exponential directions. -/
def torus_eq_exp_lieSubalgebraType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    letI := TangentLie.tangentLieRingValue (E := E) (G := G)
    letI := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
    ∀ T : Subgroup G, TorusDefs.IsTorusValue T →
    ∃ L : LieSubalgebra ℝ (𝔤[E, G]),
      (L : Set (𝔤[E, G])) = ClosedDirections.directionsValue T ∧
      (∀ X ∈ L, ∀ Y ∈ L, ⁅X, Y⁆ = 0) ∧ (T : Set G) = exp '' (L : Set (𝔤[E, G]))

/-- The exponential closure of an abelian Lie subalgebra is a torus.
Its Lie algebra contains the original subalgebra. -/
def exists_torus_expClosureType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G] [CompactSpace G],
    letI := TangentLie.tangentLieRingValue (E := E) (G := G)
    letI := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
    ∀ A : LieSubalgebra ℝ (𝔤[E, G]), (∀ X ∈ A, ∀ Y ∈ A, ⁅X, Y⁆ = 0) →
    ∃ (T : Subgroup G) (L : LieSubalgebra ℝ (𝔤[E, G])),
      (T : Set G) = closure (exp '' (A : Set (𝔤[E, G]))) ∧ TorusDefs.IsTorusValue T ∧
      (L : Set (𝔤[E, G])) = ClosedDirections.directionsValue T ∧ A ≤ L ∧
      (∀ X ∈ L, ∀ Y ∈ L, ⁅X, Y⁆ = 0) ∧ (T : Set G) = exp '' (L : Set (𝔤[E, G]))

/-- The exponential image of a maximal abelian Lie subalgebra is already
closed and is a maximal torus with that Lie algebra. -/
def exists_maximalTorus_expType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G] [CompactSpace G],
    letI := TangentLie.tangentLieRingValue (E := E) (G := G)
    letI := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
    ∀ A : LieSubalgebra ℝ (𝔤[E, G]), (∀ X ∈ A, ∀ Y ∈ A, ⁅X, Y⁆ = 0) →
    (∀ B : LieSubalgebra ℝ (𝔤[E, G]), (∀ X ∈ B, ∀ Y ∈ B, ⁅X, Y⁆ = 0) → A ≤ B → B = A) →
    ∃ T : Subgroup G, (T : Set G) = exp '' (A : Set (𝔤[E, G])) ∧
      TorusDefs.IsMaximalTorusValue T ∧
      (A : Set (𝔤[E, G])) = ClosedDirections.directionsValue T

end Specs.GeoEleven.CompactTorusClosure

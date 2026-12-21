import Mathlib.GroupTheory.Subgroup.Centralizer
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.MaximalToriConjugate
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.ClosedDirections

open scoped ContDiff Manifold

namespace Specs.GeoEleven.TorusCentralizer

/-- The centralizer of any torus in a compact connected real Lie group is connected. -/
def torusCentralizer_connectedType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [CompactSpace G] [ConnectedSpace G],
  ∀ (S : Subgroup G), TorusDefs.IsTorusValue S →
    IsConnected (Subgroup.centralizer (S : Set G) : Set G)

/-- A maximal torus is its own group centralizer. -/
def maximalTorus_centralizer_eqType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [CompactSpace G] [ConnectedSpace G],
  ∀ (T : Subgroup G), TorusDefs.IsMaximalTorusValue T →
    Subgroup.centralizer (T : Set G) = T

/-- The embedded Lie algebras of a maximal torus and its centralizer agree
inside the ambient Lie algebra, using the exponential-direction identification
of the closed subgroup theorem. -/
def maximalTorus_centralizer_lieType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [CompactSpace G] [ConnectedSpace G],
  letI := TangentLie.tangentLieRingValue (E := E) (G := G)
  letI := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  ∀ (T : Subgroup G), TorusDefs.IsMaximalTorusValue T →
    ∃ L : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, E) G),
      (L : Set (GroupLieAlgebra 𝓘(ℝ, E) G)) = ClosedDirections.directionsValue T ∧
      (L : Set (GroupLieAlgebra 𝓘(ℝ, E) G)) =
        ClosedDirections.directionsValue (Subgroup.centralizer (T : Set G))


end Specs.GeoEleven.TorusCentralizer

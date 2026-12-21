import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.CompactTorusClosure

open scoped ContDiff Manifold

namespace Specs.GeoEleven.TorusLieCentralizer

local notation "𝔤[" E "," G "]" => GroupLieAlgebra 𝓘(ℝ, E) G

/-- The embedded Lie algebra of a maximal torus is its own Lie centralizer
and is maximal among abelian Lie subalgebras of the ambient Lie algebra. -/
def maximalTorus_lieCentralizerType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [CompactSpace G] [ConnectedSpace G],
    letI := TangentLie.tangentLieRingValue (E := E) (G := G)
    letI := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
    ∀ T : Subgroup G, TorusDefs.IsMaximalTorusValue T →
    ∃ L : LieSubalgebra ℝ (𝔤[E, G]),
      (L : Set (𝔤[E, G])) = ClosedDirections.directionsValue T ∧
      (∀ X : 𝔤[E, G], (∀ Y ∈ L, ⁅X, Y⁆ = 0) ↔ X ∈ L) ∧
      (∀ B : LieSubalgebra ℝ (𝔤[E, G]),
        (∀ X ∈ B, ∀ Y ∈ B, ⁅X, Y⁆ = 0) → L ≤ B → B = L)

end Specs.GeoEleven.TorusLieCentralizer

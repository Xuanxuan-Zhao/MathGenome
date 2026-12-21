import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.EmbeddedLie
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.ClosedDirections

open scoped ContDiff Manifold

namespace Specs.GeoEleven.ClosedSubgroup

open _root_.GeoEleven

/-- A closed subgroup, with its inherited topology and group operations, has an
embedded Lie group structure whose identity tangent algebra consists of its
exponential directions. Smooth ambient maps with values in the subgroup factor
smoothly, and any other embedded structure agrees via the identity. -/
def closedSubgroupType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    letI := TangentLie.tangentLieRingValue (E := E) (G := G)
    letI := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
    ∀ (H : Subgroup G), IsClosed (H : Set G) →
      ∃ L : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, E) G),
        (L : Set (GroupLieAlgebra 𝓘(ℝ, E) G)) = ClosedDirections.directionsValue H ∧
        let A : Submodule ℝ E := L.toSubmodule
        ∃ c : ChartedSpace A H,
          letI := c
          ∃ (m : IsManifold 𝓘(ℝ, A) ∞ H) (g : LieGroup 𝓘(ℝ, A) ∞ H),
            letI := m
            letI := g
            letI := TangentLie.tangentLieRingValue (E := A) (G := H)
            letI := TangentLie.tangentLieAlgebraValue (E := A) (G := H)
            SmoothEmbedding 𝓘(ℝ, A) 𝓘(ℝ, E) (H.subtype : H → G) ∧
            (∃ e : GroupLieAlgebra 𝓘(ℝ, A) H ≃ₗ⁅ℝ⁆ L,
              ∀ v, (e v : GroupLieAlgebra 𝓘(ℝ, E) G) =
                LieGroups.groupHomDifferentialValue H.subtype v) ∧
            (∀ {F N : Type*}
              [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
              [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
              [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
              (f : N → G) (hf : ∀ x, f x ∈ H),
              ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ f →
              ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, A) ∞ (fun x => (⟨f x, hf x⟩ : H))) ∧
            (∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
              [FiniteDimensional ℝ F] (d : ChartedSpace F H),
              (letI := d
               IsManifold 𝓘(ℝ, F) ∞ H ∧
                 SmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, E) (H.subtype : H → G)) →
              SameSmoothStructure 𝓘(ℝ, F) 𝓘(ℝ, A) H d c)

end Specs.GeoEleven.ClosedSubgroup

import Mathlib.Algebra.Lie.Subalgebra
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.LieFunctor
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.EmbeddedCharts

open scoped ContDiff Manifold

namespace Specs.GeoEleven.EmbeddedLie

open _root_.GeoEleven

@[local instance]
private theorem lieGroup_minSmoothness
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] :
    LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by simp)

/-- A slice atlas makes the subgroup a smooth manifold with smoothly embedded inclusion. -/
def embeddedSubgroup_manifoldType : Prop :=
  ∀ {E A B G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    ∀ (H : Subgroup G) [c : ChartedSpace A H],
      IsSliceAtlas (E := E) B (H : Set G) c →
      IsManifold 𝓘(ℝ, A) ∞ H ∧
        SmoothEmbedding 𝓘(ℝ, A) 𝓘(ℝ, E) (H.subtype : H → G)

/-- A smooth ambient map taking values in the subgroup lifts smoothly to its slice atlas. -/
def embeddedSubgroup_factorType : Prop :=
  ∀ {E A B G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    ∀ (H : Subgroup G) [c : ChartedSpace A H],
      IsSliceAtlas (E := E) B (H : Set G) c →
      ∀ {F N : Type*}
        [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
        [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
        [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
        (f : N → G) (hf : ∀ x, f x ∈ H),
        ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ f →
        ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, A) ∞ (fun x => (⟨f x, hf x⟩ : H))

/-- The inherited multiplication and inversion are smooth in the subgroup's slice atlas. -/
def embeddedSubgroup_lieGroupType : Prop :=
  ∀ {E A B G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    ∀ (H : Subgroup G) [c : ChartedSpace A H],
      IsSliceAtlas (E := E) B (H : Set G) c →
      LieGroup 𝓘(ℝ, A) ∞ H

/-- The identity differential of the inclusion identifies the subgroup Lie algebra with its
image as a Lie subalgebra of the ambient tangent algebra. -/
def embeddedSubgroup_lieAlgebraType : Prop :=
  ∀ {E A B G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    ∀ (H : Subgroup G) [c : ChartedSpace A H] [IsManifold 𝓘(ℝ, A) ∞ H]
      [LieGroup 𝓘(ℝ, A) ∞ H],
      IsSliceAtlas (E := E) B (H : Set G) c →
      ∃ L : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, E) G),
        ∃ e : GroupLieAlgebra 𝓘(ℝ, A) H ≃ₗ⁅ℝ⁆ L,
          ∀ v, (e v : GroupLieAlgebra 𝓘(ℝ, E) G) =
            LieGroups.groupHomDifferentialValue H.subtype v

end Specs.GeoEleven.EmbeddedLie

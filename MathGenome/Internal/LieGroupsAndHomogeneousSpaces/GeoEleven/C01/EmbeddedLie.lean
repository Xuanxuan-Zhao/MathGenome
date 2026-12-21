import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.LieFunctor
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.EmbeddedCharts
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.EmbeddedLie

open scoped ContDiff Manifold

namespace GeoEleven

open Specs.GeoEleven.EmbeddedLie

open private sliceAtlas_isManifold sliceAtlas_smoothInclusion
  sliceAtlas_inclusion_injective_mfderiv from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.EmbeddedCharts

theorem embeddedSubgroup_manifold : embeddedSubgroup_manifoldType := by
  intro E A B G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H c hs
  let : IsManifold 𝓘(ℝ, A) ∞ H := sliceAtlas_isManifold hs
  exact ⟨inferInstance, ⟨sliceAtlas_smoothInclusion hs,
    sliceAtlas_inclusion_injective_mfderiv hs⟩, Topology.IsEmbedding.subtypeVal⟩

theorem embeddedSubgroup_factor : embeddedSubgroup_factorType := by
  intro E A B G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H c hs
    F N _ _ _ _ _ _ _ _ f hf hSmooth x
  let : IsManifold 𝓘(ℝ, A) ∞ H := (embeddedSubgroup_manifold H hs).1
  exact embeddedSliceFactor hs (fun y => ⟨f y, hf y⟩) x (hSmooth x)

theorem embeddedSubgroup_lieGroup : embeddedSubgroup_lieGroupType := by
  intro E A B G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H c hs
  have hManifold := embeddedSubgroup_manifold H hs
  let : IsManifold 𝓘(ℝ, A) ∞ H := hManifold.1
  have hi := hManifold.2.1.1
  let : SecondCountableTopology H := by
    change SecondCountableTopology (↥(H : Set G))
    infer_instance
  refine { contMDiff_mul := ?_, contMDiff_inv := ?_ }
  · let : ChartedSpace (A × A) (H × H) := prodChartedSpace A H A H
    let : IsManifold 𝓘(ℝ, A × A) ∞ (H × H) := by
      rw [modelWithCornersSelf_prod]
      exact IsManifold.prod H H
    have hmul : ContMDiff (𝓘(ℝ, A).prod 𝓘(ℝ, A)) 𝓘(ℝ, E) ∞
        (fun p : H × H => (H.subtype p.1) * (H.subtype p.2)) :=
      (hi.comp contMDiff_fst).mul (hi.comp contMDiff_snd)
    rw [← modelWithCornersSelf_prod] at hmul ⊢
    intro x
    exact embeddedSliceFactor hs (F := A × A) (fun p : H × H => p.1 * p.2) x (hmul x)
  · intro x
    apply embeddedSliceFactor hs (fun h : H => h⁻¹) x
    exact hi.inv x

@[local instance]
private theorem lieGroup_minSmoothness
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] :
    LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by simp)

theorem embeddedSubgroup_lieAlgebra : embeddedSubgroup_lieAlgebraType := by
  intro E A B G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H c _ _ hs
  let : SecondCountableTopology H := by
    change SecondCountableTopology (↥(H : Set G))
    infer_instance
  obtain ⟨D, hD⟩ := exists_lieHomDifferential H.subtype (sliceAtlas_smoothInclusion hs)
  have hi : Function.Injective D := by
    intro v w h
    rw [hD v, hD w] at h
    change groupHomDifferential H.subtype v = groupHomDifferential H.subtype w at h
    rw [groupHomDifferential_apply, groupHomDifferential_apply] at h
    exact sliceAtlas_inclusion_injective_mfderiv hs 1 ((tangentSpaceCast _ _ _).injective h)
  exact ⟨D.range, D.equivRangeOfInjective hi, hD⟩

end GeoEleven

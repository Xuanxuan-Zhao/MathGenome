import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.LieGroups
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.ComponentGeneration
import Mathlib.Topology.Separation.Connected

open Set Filter TopologicalSpace
open scoped ContDiff Manifold Topology

namespace GeoEleven

open Specs.GeoEleven.ComponentGeneration

theorem identityComponent_isOpen : identityComponent_isOpenType := by
  intro E G _ _ _ _ _ _ _ _ _ _
  let : LocallyConnectedSpace G := ChartedSpace.locallyConnectedSpace E G
  exact isOpen_connectedComponent

theorem identityComponent_normal : identityComponent_normalType := by
  intro E G _ _ _ _ _ _ _ _ _ _
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  constructor
  intro n hn g
  let conj : G → G := fun x => g * x * g⁻¹
  have hc : Continuous conj := (continuous_const.mul continuous_id).mul continuous_const
  have h1 : conj 1 = 1 := by simp [conj]
  have hmem := hc.image_connectedComponent_subset (1 : G) ⟨n, hn, rfl⟩
  rw [h1] at hmem
  exact hmem

theorem identityComponent_openLieGroup : identityComponent_openLieGroupType := by
  intro E G _ _ _ _ _ _ _ _ _ _ h
  let V : Opens G := ⟨component E G, h⟩
  have hmanifold : IsManifold 𝓘(ℝ, E) ∞ V := inferInstance
  let : ChartedSpace E (component E G) := V.instChartedSpace
  let : SecondCountableTopology (component E G) :=
    Subtype.secondCountableTopology (component E G : Set G)
  have hval : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (Subtype.val : V → G) :=
    contMDiff_subtype_val
  have hmul : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
      (fun p : component E G × component E G => p.1 * p.2) :=
    (ContMDiff.subtypeVal_comp_iff V _).mp
      ((hval.comp contMDiff_fst).mul (hval.comp contMDiff_snd))
  have hinv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun p : component E G => p⁻¹) :=
    (ContMDiff.subtypeVal_comp_iff V _).mp hval.inv
  have : IsManifold 𝓘(ℝ, E) ∞ (component E G) := hmanifold
  have : ContMDiffMul 𝓘(ℝ, E) ∞ (component E G) := ⟨hmul⟩
  exact ⟨⟨hmanifold, ⟨hinv⟩⟩, hval⟩

private theorem connectedComponent_subset_closure_of_mem_nhds {G : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    connectedComponent (1 : G) ⊆ (Subgroup.closure U : Set G) := by
  have hopen := (Subgroup.closure U).isOpen_of_mem_nhds
    (Filter.mem_of_superset hU Subgroup.subset_closure)
  have hclopen : IsClopen (Subgroup.closure U : Set G) :=
    ⟨(Subgroup.closure U).isClosed_of_isOpen hopen, hopen⟩
  exact hclopen.connectedComponent_subset (Subgroup.one_mem _)

theorem closure_eq_identityComponent : closure_eq_identityComponentType := by
  intro E G _ _ _ _ _ _ _ _ _ _ U hU hsub
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  exact le_antisymm ((Subgroup.closure_le (component E G)).mpr hsub)
    (connectedComponent_subset_closure_of_mem_nhds hU)

theorem identityComponent_closure_eq_top : identityComponent_closure_eq_topType := by
  intro E G _ _ _ _ _ _ _ _ _ _ U hU
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  let : ConnectedSpace (component E G) :=
    Subtype.connectedSpace isConnected_connectedComponent
  have htop : Subgroup.closure U = ⊤ := by
    have h := connectedComponent_subset_closure_of_mem_nhds hU
    rw [PreconnectedSpace.connectedComponent_eq_univ] at h
    exact top_le_iff.mp h
  refine ⟨htop, ?_⟩
  rw [← MonoidHom.map_closure, htop, Subgroup.map_top, Subgroup.range_subtype]

theorem closure_eq_top_of_connectedLieGroup : closure_eq_top_of_connectedLieGroupType := by
  intro E G _ _ _ _ _ _ _ _ _ _ _ U hU
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have h := connectedComponent_subset_closure_of_mem_nhds hU
  rw [PreconnectedSpace.connectedComponent_eq_univ] at h
  exact top_le_iff.mp h

theorem connectedLieGroup_subsingleton_of_finrank_zero :
    connectedLieGroup_subsingleton_of_finrank_zeroType := by
  intro E G _ _ _ _ _ _ _ _ _ _ _ h
  let : Subsingleton E := Module.finrank_zero_iff.mp h
  let : DiscreteTopology G := ChartedSpace.discreteTopology E G
  exact PreconnectedSpace.trivial_of_discrete

end GeoEleven

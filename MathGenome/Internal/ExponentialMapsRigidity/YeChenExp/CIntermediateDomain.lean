import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CIntermediateDomain
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Planar
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Separation.Regular

open Set D12Complex
open scoped Topology

namespace YeChenExp

/-- In a compact Hausdorff space, an open neighborhood of a component
contains a clopen neighborhood of its marked point. -/
private theorem exists_clopen_of_component_subset {X : Type*} [TopologicalSpace X]
    [T2Space X] [CompactSpace X] {x : X} {O : Set X} (hO : IsOpen O)
    (hcomp : connectedComponent x ⊆ O) :
    ∃ L : Set X, IsClopen L ∧ x ∈ L ∧ L ⊆ O := by
  let N := {L : Set X // IsClopen L ∧ x ∈ L}
  let : Nonempty N := ⟨⟨univ, isClopen_univ, mem_univ x⟩⟩
  have hdir : Directed (· ⊇ ·) (fun L : N => L.val) := by
    rintro ⟨L, hL, hxL⟩ ⟨M, hM, hxM⟩
    exact ⟨⟨L ∩ M, hL.inter hM, ⟨hxL, hxM⟩⟩, inter_subset_left, inter_subset_right⟩
  have hsubset : (⋂ L : N, L.val) ⊆ O := by
    rwa [← connectedComponent_eq_iInter_isClopen x]
  obtain ⟨L, hL⟩ := exists_subset_nhds_of_compactSpace hdir
    (fun L => L.property.1.1) (hO.mem_nhdsSet.mpr hsubset)
  exact ⟨L.val, L.property.1, L.property.2, hL⟩

/-- A component left after removing an open set from a continuum must meet
any closed superset of the removed set. -/
private theorem component_sdiff_meets_closed {X : Type*} [TopologicalSpace X] [T2Space X]
    {E B C : Set X} (hEc : IsCompact E) (hE : IsPreconnected E)
    (hB : IsOpen B) (hC : IsClosed C) (hBC : B ⊆ C) (hEB : (E ∩ B).Nonempty)
    {p : X} (hp : p ∈ E \ B) :
    (connectedComponentIn (E \ B) p ∩ C).Nonempty := by
  by_contra hn
  let F := E \ B
  have hF : IsCompact F := hEc.diff hB
  let : CompactSpace F := isCompact_iff_compactSpace.mp hF
  let pF : F := ⟨p, hp⟩
  let O : Set F := Subtype.val ⁻¹' Cᶜ
  have hO : IsOpen O := hC.isOpen_compl.preimage continuous_subtype_val
  have hcomp : connectedComponent pF ⊆ O := by
    intro y hy hyC
    apply hn
    refine ⟨y.val, ?_, hyC⟩
    rw [connectedComponentIn_eq_image hp]
    exact ⟨y, hy, rfl⟩
  obtain ⟨L, hL, hpL, hLO⟩ := exists_clopen_of_component_subset hO hcomp
  let K : Set X := Subtype.val '' L
  have hK : IsClosed K :=
    (hL.1.isCompact.image continuous_subtype_val).isClosed
  obtain ⟨A, hA, hAL⟩ := Topology.IsEmbedding.subtypeVal.isInducing.isOpen_iff.mp hL.2
  have hKA : K = E ∩ (A ∩ Cᶜ) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hzA : z ∈ Subtype.val ⁻¹' A := hAL.symm ▸ hz
      exact ⟨z.property.1, hzA, hLO hz⟩
    · rintro ⟨hyE, hyA, hyC⟩
      let z : F := ⟨y, hyE, fun hyB => hyC (hBC hyB)⟩
      have hzA : z ∈ Subtype.val ⁻¹' A := hyA
      exact ⟨z, hAL ▸ hzA, rfl⟩
  have hcover : E ⊆ (A ∩ Cᶜ) ∪ Kᶜ := by
    intro y hy
    by_cases hyK : y ∈ K
    · exact Or.inl (hKA ▸ hyK).2
    · exact Or.inr hyK
  have hdis : Disjoint (E ∩ (A ∩ Cᶜ)) (E ∩ Kᶜ) := by
    rw [← hKA]
    exact disjoint_compl_right.mono_right inter_subset_right
  have hpK : p ∈ K := ⟨pF, hpL, rfl⟩
  have hleft : (E ∩ (A ∩ Cᶜ)).Nonempty := ⟨p, hKA ▸ hpK⟩
  obtain ⟨q, hqE, hqB⟩ := hEB
  have hright : (E ∩ Kᶜ).Nonempty :=
    ⟨q, hqE, fun hqK => (hKA ▸ hqK).2.2 (hBC hqB)⟩
  obtain ⟨y, hyE, hyA, hyK⟩ := hE (A ∩ Cᶜ) Kᶜ
    (hA.inter hC.isOpen_compl) hK.isOpen_compl hcover hleft hright
  exact Set.disjoint_left.mp hdis ⟨hyE, hyA⟩ ⟨hyE, hyK⟩

theorem exists_intermediate_simplyConnected_domain :
    Specs.YeChenExp.CIntermediateDomain.exists_intermediate_simplyConnected_domain_type := by
  intro U V hU hV _ hUsc hVsc hzero hVU
  have hfront : ((closure V ∩ U) \ V).Nonempty := by
    by_contra hn
    have hcl : closure V ∩ U ⊆ V := by
      intro z hz
      by_contra hzV
      exact hn ⟨z, hz, hzV⟩
    have hUV := hU.2.2.subset_of_closure_inter_subset hV.2.1
      ⟨0, hVU.le hzero, hzero⟩ hcl
    exact hVU.not_ge hUV
  obtain ⟨w, ⟨hwcl, hwU⟩, hwV⟩ := hfront
  have hw0 : w ∉ ({0} : Set ℂ) := fun hw => hwV ((mem_singleton_iff.mp hw).symm ▸ hzero)
  obtain ⟨s, hs, hsU⟩ :=
    Metric.isOpen_iff.mp (hU.2.1.sdiff isClosed_singleton) w ⟨hwU, hw0⟩
  let r := s / 2
  have hr : 0 < r := half_pos hs
  have hclosedBall : Metric.closedBall w r ⊆ U \ {0} :=
    (Metric.closedBall_subset_ball (half_lt_self hs)).trans hsU
  let B := Metric.ball w r
  let E : Set Sphere := (sphereFinite '' V)ᶜ
  let B' := sphereFinite '' B
  let C := sphereFinite '' Metric.closedBall w r
  have hfin : Topology.IsOpenEmbedding sphereFinite := OnePoint.isOpenEmbedding_coe
  have hE : IsConnected E := (simplyConnected_iff_sphericalComplement_connected V hV).mp hVsc
  have hEc : IsCompact E := (hfin.isOpenMap V hV.2.1).isClosed_compl.isCompact
  have hB' : IsOpen B' := hfin.isOpenMap B Metric.isOpen_ball
  have hC : IsClosed C := ((isCompact_closedBall w r).image hfin.continuous).isClosed
  have hBC : B' ⊆ C := image_mono Metric.ball_subset_closedBall
  have hinfty (S : Set ℂ) : sphereInfty ∉ sphereFinite '' S := by
    rintro ⟨z, _, hz⟩
    exact OnePoint.coe_ne_infty z hz
  have hnotimage {z : ℂ} {S : Set ℂ} (hz : z ∉ S) : sphereFinite z ∉ sphereFinite '' S := by
    rintro ⟨y, hy, heq⟩
    exact hz (hfin.injective heq ▸ hy)
  have hEB : (E ∩ B').Nonempty :=
    ⟨sphereFinite w, hnotimage hwV, mem_image_of_mem _ (Metric.mem_ball_self hr)⟩
  have hi : sphereInfty ∈ E \ B' := ⟨hinfty V, hinfty B⟩
  let E₀ := connectedComponentIn (E \ B') sphereInfty
  have hE₀ : E₀ ⊆ E \ B' := connectedComponentIn_subset _ _
  have hi₀ : sphereInfty ∈ E₀ := mem_connectedComponentIn hi
  have hE₀c : IsCompact E₀ := by
    change IsCompact (connectedComponentIn (E \ B') sphereInfty)
    rw [connectedComponentIn_eq_image hi]
    let : CompactSpace (↥(E \ B')) := isCompact_iff_compactSpace.mp (hEc.diff hB')
    exact isClosed_connectedComponent.isCompact.image continuous_subtype_val
  have hE₀conn : IsConnected E₀ := isConnected_connectedComponentIn_iff.mpr hi
  obtain ⟨p, hpE₀, hpC⟩ :=
    component_sdiff_meets_closed hEc hE.isPreconnected hB' hC hBC hEB hi
  let S : Set ℂ := sphereFinite ⁻¹' E₀ᶜ
  have hVS : V ⊆ S :=
    fun z hz hzE₀ => (hE₀ hzE₀).1 (mem_image_of_mem _ hz)
  have hBS : B ⊆ S :=
    fun z hz hzE₀ => (hE₀ hzE₀).2 (mem_image_of_mem _ hz)
  have hSU : S ⊆ U := by
    let F : Set Sphere := (sphereFinite '' U)ᶜ
    have hF : IsConnected F := (simplyConnected_iff_sphericalComplement_connected U hU).mp hUsc
    have hsub : F ⊆ E \ B' := by
      intro x hx
      refine ⟨fun hxV => hx (image_mono hVU.le hxV), ?_⟩
      exact fun hxB => hx (image_mono (Metric.ball_subset_closedBall.trans
        (hclosedBall.trans sdiff_subset)) hxB)
    have hFE : F ⊆ E₀ := hF.isPreconnected.subset_connectedComponentIn (hinfty U) hsub
    intro z hz
    by_contra hzU
    exact hz (hFE (hnotimage hzU))
  let W := connectedComponentIn S (0 : ℂ)
  have hzeroS : 0 ∈ S := hVS hzero
  have hVW : V ⊆ W := hV.2.2.subset_connectedComponentIn hzero hVS
  have hBW : B ⊆ W := by
    obtain ⟨z, hzV, hzB⟩ := Metric.mem_closure_iff.mp hwcl r hr
    have hzB' : z ∈ B := Metric.mem_ball.mpr (dist_comm w z ▸ hzB)
    have hBW' : B ⊆ connectedComponentIn S z :=
      (convex_ball w r).isPreconnected.subset_connectedComponentIn hzB' hBS
    rw [← connectedComponentIn_eq (hVW hzV)] at hBW'
    exact hBW'
  have hWS : W ⊆ S := connectedComponentIn_subset _ _
  obtain ⟨hWd, hWsc⟩ :=
    spherical_continuum_planeComponent E₀ hE₀c hE₀conn hi₀ 0 hzeroS
  refine ⟨W, hWd, hWsc, mem_connectedComponentIn hzeroS,
    lt_of_le_not_ge hVW (fun h => hwV (h (hBW (Metric.mem_ball_self hr)))),
    lt_of_le_not_ge (hWS.trans hSU) ?_⟩
  obtain ⟨z, hzC, rfl⟩ := hpC
  exact fun h => (hWS (h (hclosedBall hzC).1)) hpE₀

end YeChenExp

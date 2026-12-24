import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Planar
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Base
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch15.PlanarEquivalences
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch10.Mobius

noncomputable section

open Set D12Complex
open scoped Topology

namespace YeChenExp

theorem simplyConnected_iff_sphericalComplement_connected :
    Specs.YeChenExp.Planar.simplyConnected_iff_sphericalComplement_connected_type := by
  intro U hU
  exact (PlanarEquivalences.planar_equivalences U hU).out 1 2 rfl rfl

theorem exists_holomorphicLog : Specs.YeChenExp.Planar.exists_holomorphicLog_type := by
  intro U hU hsc f hf hn
  have hlog := ((PlanarEquivalences.planar_equivalences U hU).out 1 5 rfl rfl).mp hsc
  obtain ⟨L, hL, he⟩ := hlog f hf hn
  exact ⟨L, hL, fun z hz => (congrFun Exponential.E_eq_exp (L z)).symm.trans (he z hz)⟩

private theorem finiteEmbedding : Topology.IsOpenEmbedding sphereFinite :=
  OnePoint.isOpenEmbedding_coe

private theorem finiteRange : range sphereFinite = ({sphereInfty} : Set Sphere)ᶜ :=
  OnePoint.compl_infty.symm

/-- Move a finite point to infinity by the fractional linear map with denominator
`z - a`. -/
private def poleHomeomorph (a : ℂ) : Sphere ≃ₜ Sphere := by
  let M : Mobius.Coefficients := !![0, 1; 1, -a]
  have hM : Mobius.Regular M := by
    simp [Mobius.Regular, M, Matrix.det_fin_two]
  have h := Mobius.mobiusMap_biholomorphic M hM
  exact
    { toFun := Mobius.mobiusMap M
      invFun := Mobius.mobiusMap (Mobius.inverseCoefficients M)
      left_inv := h.2.2.1
      right_inv := h.2.2.2
      continuous_toFun := continuousOn_univ.mp (sphereHolomorphicOn_continuousOn _ _ h.1)
      continuous_invFun := continuousOn_univ.mp (sphereHolomorphicOn_continuousOn _ _ h.2.1) }

private theorem poleHomeomorph_apply (a : ℂ) :
    poleHomeomorph a (sphereFinite a) = sphereInfty := by
  let M : Mobius.Coefficients := !![0, 1; 1, -a]
  have hM : Mobius.Regular M := by
    simp [Mobius.Regular, M, Matrix.det_fin_two]
  have hc : M 1 0 ≠ 0 := by simp [M]
  simpa [poleHomeomorph, M] using Mobius.mobiusMap_pole M hM hc

private theorem sphere_locallyConnected : LocallyConnectedSpace Sphere := by
  apply locallyConnectedSpace_iff_subsets_isOpen_isConnected.mpr
  have chart (f : ℂ → Sphere) (hf : Topology.IsOpenEmbedding f) (z : ℂ)
      (U : Set Sphere) (hU : U ∈ 𝓝 (f z)) :
      ∃ V : Set Sphere, V ⊆ U ∧ IsOpen V ∧ f z ∈ V ∧ IsConnected V := by
    obtain ⟨V, hVU, ho, hzV, hc⟩ :=
      locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp
        (inferInstance : LocallyConnectedSpace ℂ) z (f ⁻¹' U)
        (hf.continuous.continuousAt.preimage_mem_nhds hU)
    exact ⟨f '' V, image_subset_iff.mpr hVU, hf.isOpenMap _ ho,
      mem_image_of_mem _ hzV, hc.image f hf.continuous.continuousOn⟩
  intro p
  induction p using OnePoint.rec with
  | coe z => exact chart sphereFinite finiteEmbedding z
  | infty =>
    let e := poleHomeomorph 0
    have h := chart (e ∘ sphereFinite) (e.isOpenEmbedding.comp finiteEmbedding) 0
    simpa only [Function.comp_apply, poleHomeomorph_apply, sphereInfty, e] using h

/-- A component is closed relative to the open set that defines it. -/
private theorem closure_component_inter {X : Type*} [TopologicalSpace X] {S : Set X}
    {x : X} (hx : x ∈ S) :
    closure (connectedComponentIn S x) ∩ S ⊆ connectedComponentIn S x := by
  rw [connectedComponentIn_eq_image hx]
  rintro y ⟨hy, hyS⟩
  have hclosed : IsClosed (connectedComponent (⟨x, hx⟩ : S)) :=
    isClosed_connectedComponent
  have hpre : (Subtype.val : S → X) ⁻¹'
      closure (Subtype.val '' connectedComponent (⟨x, hx⟩ : S)) =
      connectedComponent (⟨x, hx⟩ : S) := by
    rw [← Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image, hclosed.closure_eq]
  exact ⟨⟨y, hyS⟩, by rw [← hpre]; exact hy, rfl⟩

/-- The complement of one component is the continuum together with the closures
of the other components, each of which meets the continuum. -/
private theorem connected_component_complement {X : Type*} [TopologicalSpace X]
    [ConnectedSpace X] [LocallyConnectedSpace X] {E : Set X} (hE : IsClosed E)
    (hc : IsConnected E) {p : X} :
    IsConnected (connectedComponentIn Eᶜ p)ᶜ := by
  let C := connectedComponentIn Eᶜ p
  have hCopen : IsOpen C := hE.isOpen_compl.connectedComponentIn
  have hEC : E ⊆ Cᶜ := fun _ hx hy => connectedComponentIn_subset _ _ hy hx
  refine ⟨hc.nonempty.mono hEC, isPreconnected_of_forall_pair ?_⟩
  have piece (x : X) (hx : x ∈ Cᶜ) :
      ∃ T ⊆ Cᶜ, x ∈ T ∧ E ⊆ T ∧ IsConnected T := by
    by_cases hxE : x ∈ E
    · exact ⟨E, hEC, hxE, Subset.rfl, hc⟩
    let D := connectedComponentIn Eᶜ x
    have hxD : x ∈ D := mem_connectedComponentIn hxE
    have hDopen : IsOpen D := hE.isOpen_compl.connectedComponentIn
    have hDC : D ⊆ Cᶜ := by
      intro y hy hyC
      have hCD : C = D := (connectedComponentIn_eq hyC).trans (connectedComponentIn_eq hy).symm
      exact hx (hCD ▸ hxD)
    have hcl : closure D ⊆ Cᶜ := closure_minimal hDC hCopen.isClosed_compl
    have hmeet : (E ∩ closure D).Nonempty := by
      by_contra hn
      have hclosed : IsClosed D := by
        rw [← closure_eq_iff_isClosed]
        refine Subset.antisymm (fun y hy => closure_component_inter hxE ⟨hy, ?_⟩)
          subset_closure
        exact fun hyE => hn ⟨y, hyE, hy⟩
      have hfull : D = univ := (show IsClopen D from ⟨hclosed, hDopen⟩).eq_univ ⟨x, hxD⟩
      obtain ⟨w, hw⟩ := hc.nonempty
      have hwD : w ∈ D := hfull ▸ mem_univ w
      exact connectedComponentIn_subset _ _ hwD hw
    exact ⟨E ∪ closure D, union_subset hEC hcl, Or.inr (subset_closure hxD),
      subset_union_left, hc.union hmeet ((isConnected_connectedComponentIn_iff.mpr hxE).closure)⟩
  intro x hx y hy
  obtain ⟨S, hS, hxS, hES, hcS⟩ := piece x hx
  obtain ⟨T, hT, hyT, hET, hcT⟩ := piece y hy
  obtain ⟨w, hw⟩ := hc.nonempty
  exact ⟨S ∪ T, union_subset hS hT, Or.inl hxS, Or.inr hyT,
    hcS.isPreconnected.union w (hES hw) (hET hw) hcT.isPreconnected⟩

private theorem finite_image_preimage {S : Set Sphere} (hS : sphereInfty ∉ S) :
    sphereFinite '' (sphereFinite ⁻¹' S) = S := by
  rw [image_preimage_eq_inter_range, finiteRange]
  exact inter_eq_left.mpr (fun p hp he => hS (he ▸ hp))

private theorem finite_image_component {S : Set Sphere} (hS : sphereInfty ∉ S)
    {z : ℂ} (hz : z ∈ sphereFinite ⁻¹' S) :
    sphereFinite '' connectedComponentIn (sphereFinite ⁻¹' S) z =
      connectedComponentIn S (sphereFinite z) := by
  apply Subset.antisymm
  · simpa only [finite_image_preimage hS] using
      finiteEmbedding.continuous.continuousOn.image_connectedComponentIn_subset hz
  · let C := connectedComponentIn S (sphereFinite z)
    have hC : C ⊆ S := connectedComponentIn_subset _ _
    have hCrange : C ⊆ range sphereFinite := by
      rw [finiteRange]
      exact fun p hp he => hS (he ▸ hC hp)
    have hpc : IsPreconnected (sphereFinite ⁻¹' C) :=
      isPreconnected_connectedComponentIn.preimage_of_isOpenMap
        finiteEmbedding.injective finiteEmbedding.isOpenMap hCrange
    change C ⊆ _
    rw [← finite_image_preimage (fun h => hS (hC h))]
    exact image_mono (hpc.subset_connectedComponentIn (mem_connectedComponentIn hz)
      (preimage_mono hC))

theorem spherical_continuum_planeComponent :
    Specs.YeChenExp.Planar.spherical_continuum_planeComponent_type := by
  intro E hEc hE hi z hz
  let := sphere_locallyConnected
  have hd : IsDomain (connectedComponentIn (sphereFinite ⁻¹' Eᶜ) z) :=
    ⟨⟨z, mem_connectedComponentIn hz⟩,
      (hEc.isClosed.isOpen_compl.preimage finiteEmbedding.continuous).connectedComponentIn,
      isPreconnected_connectedComponentIn⟩
  refine ⟨hd, (simplyConnected_iff_sphericalComplement_connected _ hd).mpr ?_⟩
  rw [finite_image_component (not_not_intro hi) hz]
  exact connected_component_complement hEc.isClosed hE

private theorem homeomorph_image_component {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {S : Set X} {p : X} (hp : p ∈ S) :
    e '' connectedComponentIn S p = connectedComponentIn (e '' S) (e p) := by
  apply Subset.antisymm (e.continuous.continuousOn.image_connectedComponentIn_subset hp)
  have h := e.symm.continuous.continuousOn.image_connectedComponentIn_subset
    (mem_image_of_mem e hp)
  have himage : Set.image e.symm (Set.image e S) = S := by
    rw [← Homeomorph.preimage_symm, Homeomorph.symm_symm, e.preimage_image]
  rw [himage, e.symm_apply_apply] at h
  intro y hy
  exact ⟨e.symm y, h (mem_image_of_mem e.symm hy), e.apply_symm_apply y⟩

theorem spherical_continuum_component :
    Specs.YeChenExp.Planar.spherical_continuum_component_type := by
  intro E hEc hE p hp
  let := sphere_locallyConnected
  refine ⟨hEc.isClosed.isOpen_compl.connectedComponentIn, ?_⟩
  obtain ⟨a, ha⟩ := hE.nonempty
  obtain ⟨e, he⟩ : ∃ e : Sphere ≃ₜ Sphere, e a = sphereInfty := by
    induction a using OnePoint.rec with
    | infty => exact ⟨Homeomorph.refl _, rfl⟩
    | coe a => exact ⟨poleHomeomorph a, poleHomeomorph_apply a⟩
  let F := e '' E
  have hi : sphereInfty ∈ F := ⟨a, ha, he⟩
  have hcomp : e '' Eᶜ = Fᶜ := image_compl_eq e.bijective
  have hpe : e p ∈ Fᶜ := hcomp ▸ mem_image_of_mem e hp
  have hrange : e p ∈ range sphereFinite := by
    rw [finiteRange]
    exact fun heq => hpe (heq ▸ hi)
  obtain ⟨z, hz⟩ := hrange
  have hz' : z ∈ sphereFinite ⁻¹' Fᶜ := by
    change sphereFinite z ∈ Fᶜ
    rwa [hz]
  have hsc := (spherical_continuum_planeComponent F (hEc.image e.continuous)
    (hE.image e e.continuous.continuousOn) hi z hz').2
  have hfin := (finiteEmbedding.isEmbedding.homeomorphImage
    (connectedComponentIn (sphereFinite ⁻¹' Fᶜ) z)).toHomotopyEquiv.simplyConnectedSpace_iff.mp hsc
  rw [finite_image_component (not_not_intro hi) hz', hz, ← hcomp,
    ← homeomorph_image_component e hp] at hfin
  exact (e.image (connectedComponentIn Eᶜ p)).toHomotopyEquiv.simplyConnectedSpace_iff.mpr hfin

private theorem eventually_subset_of_iInter_subset_open {K : ℕ → Set Sphere}
    (hK : Antitone K) (hc : ∀ n, IsClosed (K n)) {V : Set Sphere} (hV : IsOpen V)
    (hsub : (⋂ n, K n) ⊆ V) : ∃ n, K n ⊆ V := by
  by_contra! hn
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => K n ∩ Vᶜ) (fun n => inter_subset_inter_left _ (hK (Nat.le_succ n)))
    (fun n => by
      obtain ⟨y, hKny, hyV⟩ := not_subset.mp (hn n)
      exact ⟨y, hKny, hyV⟩)
    ((hc 0).inter hV.isClosed_compl).isCompact (fun n => (hc n).inter hV.isClosed_compl)
  exact ((mem_iInter.mp hx 0).2) (hsub (mem_iInter.mpr fun n => (mem_iInter.mp hx n).1))

theorem nested_compact_connected_intersection :
    Specs.YeChenExp.Planar.nested_compact_connected_intersection_type := by
  intro K hK hcompact hconn
  have hclosed : ∀ n, IsClosed (K n) := fun n => (hcompact n).isClosed
  have hlim : IsClosed (⋂ n, K n) := isClosed_iInter hclosed
  refine ⟨hlim.isCompact, ⟨?_, ?_⟩⟩
  · exact IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
      (fun n => hK (Nat.le_succ n)) (fun n => (hconn n).nonempty) (hcompact 0) hclosed
  · rw [isPreconnected_iff_subset_of_fully_disjoint_closed hlim]
    intro A B hA hB hcover hAB
    obtain ⟨u, v, hu, hv, hAu, hBv, huv⟩ := normal_separation hA hB hAB
    obtain ⟨n, hn⟩ := eventually_subset_of_iInter_subset_open hK hclosed (hu.union hv)
      (hcover.trans (union_subset_union hAu hBv))
    rcases (hconn n).isPreconnected.subset_or_subset hu hv huv hn with hnu | hnv
    · exact Or.inl fun x hx =>
        (hcover hx).resolve_right (fun hxB => disjoint_left.mp huv (hnu (mem_iInter.mp hx n)) (hBv hxB))
    · exact Or.inr fun x hx =>
        (hcover hx).resolve_left (fun hxA => disjoint_left.mp huv (hAu hxA) (hnv (mem_iInter.mp hx n)))

private theorem connected_monotone_union {X : Type*} [TopologicalSpace X] {U : ℕ → Set X}
    (hU : Monotone U) (hc : ∀ n, IsConnected (U n)) : IsConnected (⋃ n, U n) :=
  IsConnected.iUnion_of_chain hc fun n =>
    (hc n).nonempty.mono (subset_inter Subset.rfl (hU (Nat.le_succ n)))

theorem increasing_domain_union : Specs.YeChenExp.Planar.increasing_domain_union_type := by
  intro U hU hd hsc
  have hc : IsConnected (⋃ n, U n) :=
    connected_monotone_union hU fun n => ⟨(hd n).1, (hd n).2.2⟩
  have hd' : IsDomain (⋃ n, U n) :=
    ⟨hc.nonempty, isOpen_iUnion (fun n => (hd n).2.1), hc.isPreconnected⟩
  refine ⟨hd', (simplyConnected_iff_sphericalComplement_connected _ hd').mpr ?_⟩
  rw [image_iUnion, compl_iUnion]
  exact (nested_compact_connected_intersection (fun n => (sphereFinite '' U n)ᶜ)
    (fun _ _ h => compl_subset_compl.mpr (image_mono (hU h)))
    (fun n => (finiteEmbedding.isOpenMap _ (hd n).2.1).isClosed_compl.isCompact)
    (fun n => (simplyConnected_iff_sphericalComplement_connected _ (hd n)).mp (hsc n))).2

theorem decreasing_domain_component :
    Specs.YeChenExp.Planar.decreasing_domain_component_type := by
  intro U hU hd hsc z hz
  let F := ⋃ n, (sphereFinite '' U n)ᶜ
  have hi (n : ℕ) : sphereInfty ∈ (sphereFinite '' U n)ᶜ :=
    fun ⟨w, _, hw⟩ => OnePoint.coe_ne_infty w hw
  have hFc : IsConnected F :=
    connected_monotone_union (fun _ _ h => compl_subset_compl.mpr (image_mono (hU h)))
      (fun n => (simplyConnected_iff_sphericalComplement_connected _ (hd n)).mp (hsc n))
  have heq : sphereFinite ⁻¹' (closure F)ᶜ = interior (⋂ n, U n) := by
    simp only [← interior_compl, finiteEmbedding.isOpenMap.preimage_interior_eq_interior_preimage
      finiteEmbedding.continuous, F, compl_iUnion, compl_compl, preimage_iInter,
      preimage_image_eq _ finiteEmbedding.injective]
  rw [← heq] at hz ⊢
  exact spherical_continuum_planeComponent (closure F) isClosed_closure.isCompact hFc.closure
    (subset_closure (mem_iUnion.mpr ⟨0, hi 0⟩)) z hz

end YeChenExp

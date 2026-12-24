import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Lift
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Coverdefs
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
import Mathlib.Analysis.Convex.Contractible
import Batteries.Tactic.OpenPrivate

open Function Set Filter Topology
open scoped ContinuousMap

noncomputable section

namespace YeChenII.Lift

open GermSpec LiftSpec CoverdefsSpec

theorem pointed_lift : pointed_lift_type := by
  intro E B A _ _ _ _ _ p hp f a e he
  exact hp.2.existsUnique_continuousMap_lifts f a e he

theorem deck_existsUnique : deck_existsUnique_type := by
  intro E B _ _ _ _ p hp e e' he
  let f : C(E, B) := ⟨p, hp.2.continuous⟩
  obtain ⟨g, ⟨hg, hpg⟩, _⟩ := pointed_lift hp f e e' he.symm
  obtain ⟨k, ⟨hk, hpk⟩, _⟩ := pointed_lift hp f e' e he
  change p ∘ g = p at hpg
  change p ∘ k = p at hpk
  have hkg : (k : E → E) ∘ g = id :=
    hp.2.eq_of_comp_eq (k.continuous.comp g.continuous) continuous_id
      (by rw [← comp_assoc, hpk, hpg]; rfl) e (by simp [hg, hk])
  have hgk : (g : E → E) ∘ k = id :=
    hp.2.eq_of_comp_eq (g.continuous.comp k.continuous) continuous_id
      (by rw [← comp_assoc, hpg, hpk]; rfl) e' (by simp [hg, hk])
  let H : E ≃ₜ E :=
    { toFun := g
      invFun := k
      left_inv := congr_fun hkg
      right_inv := congr_fun hgk
      continuous_toFun := g.continuous
      continuous_invFun := k.continuous }
  refine ⟨H, ⟨hg, hpg⟩, fun h hh => ?_⟩
  apply Homeomorph.ext
  exact congr_fun (hp.2.eq_of_comp_eq h.continuous g.continuous
    (hh.2.trans hpg.symm) e (hh.1.trans hg.symm))

theorem nonnull_projected_loop : nonnull_projected_loop_type := by
  intro E B _ _ p hp e γ hn hproj
  apply hn
  have hrel := (hp.2.homotopicRel_iff_comp
    (f₀ := γ.toContinuousMap) (f₁ := (Path.refl e).toContinuousMap)
    (S := {(0 : unitInterval), 1}) ⟨0, by simp, by simp⟩).mpr
  apply hrel
  change ContinuousMap.HomotopicRel (γ.map hp.2.continuous).toContinuousMap
    (Path.refl (p e)).toContinuousMap _
  exact hproj

open private homeChart homeChart_equiv chart_inverse_continuous analytic_germ from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs

private theorem model_basis {M : Model} :
    HasSimplyConnectedNeighborhoodBasis M.Point := by
  intro x W hW hx
  let c := homeChart (chosenChart M x)
  have hc : x ∈ c.source := by
    change x ∈ (homeChart (chosenChart M x)).toPartialEquiv.source
    rw [homeChart_equiv]
    exact Germs.chart_valid M x
  let F : c.source → ℂ := Subtype.val ∘ c.toHomeomorphSourceTarget
  have hF : IsOpenEmbedding F :=
    c.open_target.isOpenEmbedding_subtypeVal.comp c.toHomeomorphSourceTarget.isOpenEmbedding
  let W' : Set c.source := Subtype.val ⁻¹' W
  have ho : IsOpen (F '' W') :=
    hF.isOpenMap _ (hW.preimage continuous_subtype_val)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp ho (F ⟨x, hc⟩) ⟨⟨x, hc⟩, hx, rfl⟩
  let D := F ⁻¹' Metric.ball (F ⟨x, hc⟩) r
  have hD : IsOpen D := Metric.isOpen_ball.preimage hF.continuous
  have hxD : (⟨x, hc⟩ : c.source) ∈ D := Metric.mem_ball_self hr
  have hDr : Metric.ball (F ⟨x, hc⟩) r ⊆ range F :=
    hball.trans (image_subset_range _ _)
  let H := hF.toIsEmbedding.homeomorphOfSubsetRange hDr
  let : ContractibleSpace (Metric.ball (F ⟨x, hc⟩) r) :=
    (convex_ball _ _).contractibleSpace ⟨_, Metric.mem_ball_self hr⟩
  have : ContractibleSpace D := H.contractibleSpace_iff.mpr inferInstance
  have hval := IsEmbedding.subtypeVal (p := (· ∈ c.source))
  let J := hval.homeomorphImage D
  refine ⟨Subtype.val '' D, c.open_source.isOpenEmbedding_subtypeVal.isOpenMap _ hD,
    ⟨⟨x, hc⟩, hxD, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, heq⟩ := hball hy
    exact hF.injective heq ▸ hz
  · change SimplyConnectedSpace (Subtype.val '' D)
    have : ContractibleSpace (Subtype.val '' D) := J.contractibleSpace_iff.mp inferInstance
    infer_instance

private theorem locallyPathConnected_of_basis {X : Type*} [TopologicalSpace X]
    (h : HasSimplyConnectedNeighborhoodBasis X) : LocallyPathConnectedSpace X := by
  apply LocallyPathConnectedSpace.of_bases (ι := Set X)
    (p := fun x D => IsOpen D ∧ x ∈ D ∧ IsSimplyConnected D) (s := fun _ (D : Set X) => D)
  · intro x
    refine ⟨fun W => ⟨?_, ?_⟩⟩
    · intro hW
      obtain ⟨V, hVW, hV, hx⟩ := mem_nhds_iff.mp hW
      obtain ⟨D, hD, hxD, hDV, hs⟩ := h x V hV hx
      exact ⟨D, ⟨hD, hxD, hs⟩, hDV.trans hVW⟩
    · rintro ⟨D, ⟨hD, hxD, _⟩, hDW⟩
      exact mem_of_superset (hD.mem_nhds hxD) hDW
  · intro x D hD
    let : SimplyConnectedSpace D := hD.2.2
    exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance

theorem domain_neighborhood_basis : domain_neighborhood_basis_type := by
  intro M U hU x W hW hxW
  have he := hU.isOpenEmbedding_subtypeVal
  obtain ⟨D, hD, hxD, hsub, hs⟩ :=
    model_basis (M := M) x (Subtype.val '' W) (he.isOpenMap _ hW) ⟨x, hxW, rfl⟩
  let V : Set U := Subtype.val ⁻¹' D
  have hDr : D ⊆ range (Subtype.val : U → M.Point) :=
    hsub.trans (image_subset_range _ _)
  refine ⟨V, hD.preimage continuous_subtype_val, hxD, ?_, ?_⟩
  · intro y hy
    obtain ⟨z, hz, heq⟩ := hsub hy
    exact he.injective heq ▸ hz
  · have : SimplyConnectedSpace D := hs
    exact (he.toIsEmbedding.homeomorphOfSubsetRange hDr).toHomotopyEquiv.simplyConnectedSpace

theorem unitDisk_simplyConnected : unitDisk_simplyConnected_type := by
  change SimplyConnectedSpace (Metric.ball (0 : ℂ) 1)
  let : ContractibleSpace (Metric.ball (0 : ℂ) 1) :=
    (convex_ball _ _).contractibleSpace ⟨0, Metric.mem_ball_self zero_lt_one⟩
  infer_instance

private theorem eqOn_holomorphic {A E : Model} {W : Set A.Point}
    {g k : A.Point → E.Point} (hk : Holomorphic W k)
    (hW : IsOpen W) (he : EqOn g k W) {x : A.Point} (hx : x ∈ W) :
    ContinuousAt g x ∧ ∀ (c : A.Chart) (d : E.Chart),
      x ∈ (chart c).source → g x ∈ (chart d).source →
        D12Complex.HolomorphicGermAt (coordinateMap c d g) (chart c x) := by
  have h := ((Germs.holomorphic_iff W k).mp hk).2 x hx
  have he' : g =ᶠ[𝓝 x] k := Filter.mem_of_superset (hW.mem_nhds hx) (fun _ hz => he hz)
  refine ⟨h.1.congr_of_eventuallyEq he', ?_⟩
  intro c d hc hd
  rw [he hx] at hd
  have hi := chart_inverse_continuous c ((chart c).map_source hc)
  have ht : Tendsto (chart c).symm (𝓝 (chart c x)) (𝓝 x) := by
    simpa only [(chart c).left_inv hc] using hi.tendsto
  have hcEq : coordinateMap c d g =ᶠ[𝓝 (chart c x)] coordinateMap c d k := by
    filter_upwards [ht (hW.mem_nhds hx)] with z hz
    exact congrArg (chart d) (he hz)
  exact analytic_germ.mpr ((analytic_germ.mp (h.2 c d hc hd)).congr hcEq.symm)

theorem holomorphic_lift : holomorphic_lift_type := by
  intro A E B D U V p f g hp hf hg hmap he
  have hf' := (Germs.holomorphic_iff D f).mp hf
  refine (Germs.holomorphic_iff D g).mpr ⟨hf'.1, fun x hx => ?_⟩
  obtain ⟨W, Z, k, hW, hZ, hxW, hxZ, _, _, _, _, hk, _, hkZ⟩ :=
    hp.2.2.2 (g x) (hmap hx)
  have hgopen : IsOpen (D ∩ g ⁻¹' W) := hg.isOpen_inter_preimage hf'.1 hW
  have hfcont : ContinuousOn f D := fun y hy => (hf'.2 y hy).1.continuousWithinAt
  have hfopen : IsOpen (D ∩ f ⁻¹' Z) := hfcont.isOpen_inter_preimage hf'.1 hZ
  let O := (D ∩ g ⁻¹' W) ∩ (D ∩ f ⁻¹' Z)
  have hO := hgopen.inter hfopen
  have hxO : x ∈ O := ⟨⟨hx, hxW⟩, ⟨hx, show f x ∈ Z from (he hx) ▸ hxZ⟩⟩
  have hfO : Holomorphic O f :=
    (Germs.holomorphic_iff O f).mpr ⟨hO, fun y hy => hf'.2 y hy.1.1⟩
  have hcomp := Germs.holomorphic_comp hfO hkZ (show MapsTo f O Z from fun y hy => hy.2.2)
  have heO : EqOn g (k ∘ f) O := by
    intro y hy
    have hpgy := he hy.1.1
    change p (g y) = f y at hpgy
    simpa only [comp_apply, ← hpgy] using (hk hy.1.2).symm
  exact eqOn_holomorphic hcomp hO heO hxO

theorem pointed_holomorphic_lift : pointed_holomorphic_lift_type := by
  classical
  intro A E B D U V p f a e hs hp hf hmap ha he hpe
  let : SimplyConnectedSpace D := hs
  have hf' := (Germs.holomorphic_iff D f).mp hf
  let := locallyPathConnected_of_basis (domain_neighborhood_basis hf'.1)
  obtain ⟨hUV, hsurj, hcov⟩ := hp.2.2.1
  let fD : C(D, V) := ⟨fun z => ⟨f z, hmap z.property⟩,
    (continuousOn_iff_continuous_domRestrict.mp
      (fun z hz => (hf'.2 z hz).1.continuousWithinAt)).subtype_mk _⟩
  obtain ⟨G, ⟨hGa, hG⟩, huniq⟩ :=
    pointed_lift ⟨hsurj, hcov⟩ fD ⟨a, ha⟩ ⟨e, he⟩ (Subtype.ext hpe)
  let g : A.Point → E.Point := fun x => if hx : x ∈ D then (G ⟨x, hx⟩).val else e
  have hcoe (x : D) : g x = (G x).val := dite_eq_left x.property
  have hgcont : ContinuousOn g D := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp G.continuous).congr (fun x => (hcoe x).symm)
  have hgmap : MapsTo g D U := fun x hx => hcoe ⟨x, hx⟩ ▸ (G ⟨x, hx⟩).property
  have hga : g a = e := (hcoe ⟨a, ha⟩).trans (congrArg Subtype.val hGa)
  have hge : EqOn (p ∘ g) f D := by
    intro x hx
    change p (g x) = f x
    rw [hcoe ⟨x, hx⟩]
    exact congrArg Subtype.val (congr_fun hG ⟨x, hx⟩)
  refine ⟨g, holomorphic_lift hp hf hgcont hgmap hge, hgmap, hga, hge, ?_⟩
  intro g' hcont hmap' ha' hproj x hx
  let G' : C(D, U) := ⟨fun z => ⟨g' z, hmap' z.property⟩,
    (continuousOn_iff_continuous_domRestrict.mp hcont).subtype_mk _⟩
  have heq : G' = G := huniq G' ⟨Subtype.ext ha', funext fun z => Subtype.ext (hproj z.property)⟩
  exact (congrArg (fun F : C(D, U) => (F ⟨x, hx⟩).val) heq).trans (hcoe ⟨x, hx⟩).symm


private theorem discrete_fiber {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]
    {p : E → B} (hp : IsLocalHomeomorph p) (b : B) : DiscreteTopology (p ⁻¹' {b}) := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro e
  obtain ⟨W, hW, heW, hj⟩ := hp.isLocallyInjective e
  have h : (Subtype.val : (p ⁻¹' {b}) → E) ⁻¹' W = {e} := by
    ext e'
    refine ⟨fun he' => ?_, fun he' => (mem_singleton_iff.mp he').symm ▸ heW⟩
    exact mem_singleton_iff.mpr (Subtype.ext (hj he' heW (e'.property.trans e.property.symm)))
  exact h ▸ hW.preimage continuous_subtype_val

/-- Continuous sections through each point of the preimage give one open sheet per fiber point. -/
private theorem product_of_sections {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]
    {p : E → B} (hp : IsLocalHomeomorph p) {D : Set B} (hD : IsOpen D)
    (b : D) (hs : ∀ (a : D) (e : E), p e = a →
      ∃! s : C(D, E), s a = e ∧ p ∘ s = Subtype.val) :
    ∃ H : (p ⁻¹' D) ≃ₜ D × (p ⁻¹' {b.val}), ∀ e, (H e).1.val = p e := by
  let := discrete_fiber hp b.val
  let s (e : p ⁻¹' {b.val}) : C(D, E) := (hs b e e.property).choose
  have hsb (e : p ⁻¹' {b.val}) : s e b = e := (hs b e e.property).choose_spec.1.1
  have hps (e : p ⁻¹' {b.val}) : p ∘ s e = Subtype.val := (hs b e e.property).choose_spec.1.2
  let F : D × (p ⁻¹' {b.val}) → (p ⁻¹' D) :=
    fun (a, e) => ⟨s e a, by rw [mem_preimage, ← comp_apply (f := p) (g := s e), hps]; exact a.property⟩
  have hF : ∀ a e, p (F (a, e)).val = a.val := fun a e => congr_fun (hps e) a
  have hcont : Continuous F := continuous_prod_of_discrete_right.mpr fun e =>
    (s e).continuous.subtype_mk _
  have hopen : IsOpenMap F := by
    apply isOpenMap_prod_of_discrete_right.mpr
    intro e O hO
    have hsec : IsOpenEmbedding (s e) :=
      hp.isOpenEmbedding_of_comp ((hps e).symm ▸ hD.isOpenEmbedding_subtypeVal) (s e).continuous
    have hpre : (Subtype.val : (p ⁻¹' D) → E) ⁻¹' ((s e) '' O) = (fun a => F (a, e)) '' O := by
      ext z
      constructor
      · rintro ⟨a, ha, hz⟩
        exact ⟨a, ha, Subtype.ext hz⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨a, ha, rfl⟩
    rw [← hpre]
    exact (hsec.isOpenMap O hO).preimage continuous_subtype_val
  have hinj : Injective F := by
    rintro ⟨a, e⟩ ⟨a', e'⟩ heq
    have haa : a = a' := Subtype.ext ((hF a e).symm.trans (heq ▸ hF a' e'))
    subst a'
    have hv : s e a = s e' a := congrArg Subtype.val heq
    have hun := (hs a (s e a) (congr_fun (hps e) a)).choose_spec.2
    have hse : s e = s e' :=
      (hun (s e) ⟨rfl, hps e⟩).trans (hun (s e') ⟨hv.symm, hps e'⟩).symm
    exact Prod.ext rfl (Subtype.ext ((hsb e).symm.trans (hse ▸ hsb e')))
  have hsurj : Surjective F := by
    intro z
    let a : D := ⟨p z, z.property⟩
    obtain ⟨t, ⟨hta, hpt⟩, _⟩ := hs a z rfl
    let e : p ⁻¹' {b.val} := ⟨t b, congr_fun hpt b⟩
    have hst := (hs b e e.property).choose_spec.2 t ⟨rfl, hpt⟩
    exact ⟨(a, e), Subtype.ext ((congrArg (fun f : C(D, E) => f a) hst).symm.trans hta)⟩
  let H := (IsHomeomorph.homeomorph F ⟨hcont, hopen, hinj, hsurj⟩).symm
  refine ⟨H, fun e => ?_⟩
  have he : F (H e) = e := H.symm_apply_apply e
  exact (hF (H e).1 (H e).2).symm.trans (congrArg (fun z : p ⁻¹' D => p z) he)

theorem split_cover : split_cover_type := by
  intro E B _ _ _ _ p hp b
  let IB : (univ : Set B) ≃ₜ B := Homeomorph.Set.univ B
  let IE : (p ⁻¹' (univ : Set B)) ≃ₜ E :=
    (Homeomorph.setCongr (preimage_univ : p ⁻¹' (univ : Set B) = univ)).trans (Homeomorph.Set.univ E)
  have : SimplyConnectedSpace (univ : Set B) := IB.toHomotopyEquiv.simplyConnectedSpace
  have : LocallyPathConnectedSpace (univ : Set B) := isOpen_univ.locallyPathConnectedSpace
  have hs (a : (univ : Set B)) (e : E) (he : p e = a) :
      ∃! s : C((univ : Set B), E), s a = e ∧ p ∘ s = Subtype.val :=
    pointed_lift hp ⟨Subtype.val, continuous_subtype_val⟩ a e he
  obtain ⟨H, hH⟩ :=
    product_of_sections hp.2.isLocalHomeomorph isOpen_univ (⟨b, mem_univ b⟩ : (univ : Set B)) hs
  exact ⟨(hp.2 b).discreteTopology_fiber,
    IE.symm.trans (H.trans (IB.prodCongr (Homeomorph.refl _))), fun e => hH (IE.symm e)⟩

theorem disk_splitting : disk_splitting_type := by
  intro E _ p hp b
  have : SimplyConnectedSpace DiskSpec.unitDisk := unitDisk_simplyConnected
  have : LocallyPathConnectedSpace DiskSpec.unitDisk :=
    (Metric.isOpen_ball : IsOpen DiskSpec.unitDisk).locallyPathConnectedSpace
  exact split_cover hp b

theorem cover_comp : cover_comp_type := by
  intro E B C _ _ _ _ p q hb hp hq
  refine ⟨hq.1.comp hp.1, fun x => ?_⟩
  obtain ⟨D, hD, hx, _, hs⟩ := hb x univ isOpen_univ (mem_univ x)
  have : SimplyConnectedSpace D := hs
  have : LocallyPathConnectedSpace D := hD.locallyPathConnectedSpace
  let r := q ∘ p
  have hl := hq.2.isLocalHomeomorph.comp hp.2.isLocalHomeomorph
  have hsections (a : D) (e : E) (he : r e = a) :
      ∃! s : C(D, E), s a = e ∧ r ∘ s = Subtype.val := by
    obtain ⟨t, ⟨hta, htq⟩, htu⟩ :=
      pointed_lift hq (⟨Subtype.val, continuous_subtype_val⟩ : C(D, C)) a (p e) he
    obtain ⟨s, ⟨hsa, hsp⟩, hsu⟩ := pointed_lift hp t a e hta.symm
    refine ⟨s, ⟨hsa, ?_⟩, ?_⟩
    · change (q ∘ p) ∘ s = _
      rw [comp_assoc, hsp]
      exact htq
    · rintro s' ⟨he', hp'⟩
      let t' : C(D, B) := (⟨p, hp.2.continuous⟩ : C(E, B)).comp s'
      have ht' : t' = t := htu t' ⟨congrArg p he', hp'⟩
      exact hsu s' ⟨he', congrArg (fun f : C(D, B) => (f : D → B)) ht'⟩
  obtain ⟨H, hH⟩ := product_of_sections hl hD (⟨x, hx⟩ : D) hsections
  exact ⟨discrete_fiber hl x, D, hx, hD, hD.preimage hl.continuous, H, hH⟩

theorem holomorphic_cover_comp : holomorphic_cover_comp_type := by
  intro A E B D U V p q hp hq
  obtain ⟨hp, hU, ⟨hpmap, hpsurj, hpcov⟩, hpinv⟩ := hp
  obtain ⟨hq, hV, ⟨hqmap, hqsurj, hqcov⟩, hqinv⟩ := hq
  have hb := domain_neighborhood_basis hV
  let := locallyPathConnected_of_basis hb
  have hcover := cover_comp hb ⟨hpsurj, hpcov⟩ ⟨hqsurj, hqcov⟩
  refine ⟨Germs.holomorphic_comp hp hq hpmap, hV, ⟨hqmap.comp hpmap, hcover⟩, ?_⟩
  intro x hx
  obtain ⟨W, Z, g, hW, hZ, hxW, hpZ, hWU, hZU, hpW, hgZ, hgl, hgr, hg⟩ := hpinv x hx
  obtain ⟨Y, T, k, hY, hT, hpY, hqT, hYU, hTV, hqY, hkT, hkl, hkr, hk⟩ :=
    hqinv (p x) (hpmap hx)
  have hhc := (Germs.holomorphic_iff T k).mp hk
  have hkc : ContinuousOn k T := fun t ht => (hhc.2 t ht).1.continuousWithinAt
  have hhp := (Germs.holomorphic_iff D p).mp hp
  have hpc : ContinuousOn p W := fun w hw => (hhp.2 w (hWU hw)).1.continuousWithinAt
  let W' := W ∩ p ⁻¹' Y
  let T' := T ∩ k ⁻¹' Z
  have hTo : IsOpen T' := hkc.isOpen_inter_preimage hT hZ
  have hk' : Holomorphic T' k :=
    (Germs.holomorphic_iff T' k).mpr ⟨hTo, fun t ht => hhc.2 t ht.1⟩
  refine ⟨W', T', g ∘ k, hpc.isOpen_inter_preimage hW hY, hTo, ⟨hxW, hpY⟩,
    ⟨hqT, show k (q (p x)) ∈ Z by rwa [hkl hpY]⟩, fun _ hw => hWU hw.1, fun _ ht => hTV ht.1,
    ?_, ?_, ?_, ?_, Germs.holomorphic_comp hk' hg (fun _ ht => ht.2)⟩
  · intro w hw
    exact ⟨hqY hw.2, show k (q (p w)) ∈ Z by rw [hkl hw.2]; exact hpW hw.1⟩
  · intro t ht
    exact ⟨hgZ ht.2, show p (g (k t)) ∈ Y by rw [hgr ht.2]; exact hkT ht.1⟩
  · intro w hw
    simpa only [comp_apply, hkl hw.2] using hgl hw.1
  · intro t ht
    simpa only [comp_apply, hgr ht.2] using hkr ht.1


private theorem holomorphic_id {B : Model} {D : Set B.Point} (hD : IsOpen D) :
    Holomorphic D (id : B.Point → B.Point) := by
  cases B with
  | plane => exact ⟨hD, fun _ _ => differentiableAt_id⟩
  | sphere =>
    refine ⟨hD, fun x _ => ⟨continuousAt_id, ?_⟩⟩
    let c := chosenChart .sphere x
    have hc := Germs.chart_valid .sphere x
    refine ⟨c, c, hc, hc, analytic_germ.mpr (analyticAt_id.congr ?_)⟩
    have ht : IsOpen (chart c).target := by
      rw [← homeChart_equiv]
      exact (homeChart c).open_target
    filter_upwards [ht.mem_nhds ((chart c).map_source hc)] with z hz
    exact ((chart c).right_inv hz).symm

theorem holomorphic_sheet : holomorphic_sheet_type := by
  intro E B D V U p a e hp hD hs hDV ha he hpe
  have hU := ((Germs.holomorphic_iff U p).mp hp.1).1
  obtain ⟨g, hg, hgU, hga, hpg, _⟩ :=
    pointed_holomorphic_lift hs hp (holomorphic_id hD) (show MapsTo id D V from hDV) ha he hpe
  obtain ⟨hpV, _, hpc⟩ := hp.2.2.1
  let pU : U → V := fun x => ⟨p x, hpV x.property⟩
  let s : D → U := fun z => ⟨g z, hgU z.property⟩
  have hgc : ContinuousOn g D := fun z hz =>
    (((Germs.holomorphic_iff D g).mp hg).2 z hz).1.continuousWithinAt
  have hsc : Continuous s := (continuousOn_iff_continuous_domRestrict.mp hgc).subtype_mk _
  have heq : pU ∘ s = (Set.inclusion hDV : D → V) :=
    funext fun x => Subtype.ext (hpg x.property)
  have hi : IsOpenEmbedding (Set.inclusion hDV : D → V) :=
    hp.2.1.isOpenEmbedding_subtypeVal.of_comp (Set.inclusion hDV) (by
      change IsOpenEmbedding (Subtype.val : D → B.Point)
      exact hD.isOpenEmbedding_subtypeVal)
  have hsopen : IsOpenEmbedding s := hpc.isLocalHomeomorph.isOpenEmbedding_of_comp (heq ▸ hi) hsc
  let W := range (Subtype.val ∘ s)
  have ho : IsOpen W := (hU.isOpenEmbedding_subtypeVal.comp hsopen).isOpen_range
  refine ⟨W, g, ho, ?_, hga, hg, ?_, ?_, ?_, hpg⟩
  · rintro _ ⟨x, rfl⟩
    exact hgU x.property
  · intro x hx
    exact ⟨⟨x, hx⟩, rfl⟩
  · rintro _ ⟨x, rfl⟩
    change p (g x) ∈ D
    rw [show p (g x) = x from hpg x.property]
    exact x.property
  · rintro _ ⟨x, rfl⟩
    change g (p (g x)) = g x
    rw [show p (g x) = x from hpg x.property]

private theorem holomorphic_deck_representative {E B : Model} {U : Set E.Point} {V : Set B.Point}
    {p : E.Point → B.Point} (hp : HolomorphicCover U V p) (h : U ≃ₜ U)
    (he : ∀ x : U, p (h x).val = p x.val) :
    ∃ g : E.Point → E.Point, Holomorphic U g ∧ ∀ x : U, g x = (h x).val := by
  classical
  let g : E.Point → E.Point := fun x => if hx : x ∈ U then (h ⟨x, hx⟩).val else x
  have hg (x : U) : g x = (h x).val := dite_eq_left x.property
  have hgc : ContinuousOn g U := continuousOn_iff_continuous_domRestrict.mpr
    ((continuous_subtype_val.comp h.continuous).congr fun x => (hg x).symm)
  have hgU : MapsTo g U U := fun x hx => hg ⟨x, hx⟩ ▸ (h ⟨x, hx⟩).property
  have hpg : EqOn (p ∘ g) p U := fun x hx =>
    (congrArg p (hg ⟨x, hx⟩)).trans (he ⟨x, hx⟩)
  exact ⟨g, holomorphic_lift hp hp.1 hgc hgU hpg, hg⟩

theorem holomorphic_deck : holomorphic_deck_type := by
  intro E B U V p hp h hh
  obtain ⟨g, hg, hge⟩ := holomorphic_deck_representative hp h hh
  obtain ⟨k, hk, hke⟩ := holomorphic_deck_representative hp h.symm (fun x => by
    simpa only [h.apply_symm_apply] using (hh (h.symm x)).symm)
  exact ⟨g, k, hg, hk, hge, hke⟩

end YeChenII.Lift

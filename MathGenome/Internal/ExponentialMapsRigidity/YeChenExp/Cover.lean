import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Cover
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Geometry
import Mathlib.Analysis.Convex.Contractible
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch07.SphereTopology
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch05.LocalHolomorphicInverse

noncomputable section

open Function Set Filter Topology
open scoped ContinuousMap unitInterval

namespace YeChenExp.Cover

open Specs.YeChenExp.Cover

universe u v w
section Topology
variable {E : Type u} {B : Type v} {A : Type w}
  [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace A] {p : E → B}

theorem path_lifting : path_lifting_type := by
  intro E B _ _ p hp γ e he
  refine ⟨hp.liftPath γ e he.symm, ⟨hp.liftPath_zero .., hp.liftPath_lifts ..⟩, ?_⟩
  rintro Γ ⟨h₀, hΓ⟩
  exact (hp.eq_liftPath_iff' ..).mpr ⟨hΓ, h₀⟩

theorem homotopy_lifting : homotopy_lifting_type := by
  intro E B A _ _ _ p hp H f h
  let h₀ a := (h a).symm
  refine ⟨hp.liftHomotopy H f h₀, ⟨fun a => hp.liftHomotopy_zero H f h₀ a, hp.liftHomotopy_lifts ..⟩, ?_⟩
  rintro L ⟨hL₀, hL⟩
  exact (hp.eq_liftHomotopy_iff' h₀ L).mpr ⟨hL, hL₀⟩

theorem lifted_endpoints : lifted_endpoints_type := by
  intro E B _ _ p hp H L hL ht s
  apply hp.const_of_comp (g := fun z : unitInterval => L (1, z)) (by fun_prop) _ s 0
  intro t t'
  exact (congr_fun hL (1, t)).trans ((ht t).trans ((ht t').symm.trans
    (congr_fun hL (1, t')).symm))

private theorem locallyPathConnected_of_basis (hb : SimplyConnectedBasis B) :
    LocallyPathConnectedSpace B := by
  refine ⟨fun x => (nhds_basis_opens x).to_hasBasis ?_ ?_⟩
  · intro V hV
    obtain ⟨D, hD, hxD, hDV, hsc⟩ := hb x V hV.2 hV.1
    exact ⟨D, ⟨hD.mem_nhds hxD, hsc.isPathConnected⟩, hDV⟩
  · exact fun D hD => (nhds_basis_opens x).mem_iff.mp hD.1

private theorem evenlyCovered_of_sections (hp : IsLocalHomeomorph p)
    {D : Set B} (hD : IsOpen D) {b : B} (hb : b ∈ D)
    (hs : ∀ (a : D) (e : E), p e = a →
      ∃! s : C(D, E), s a = e ∧ p ∘ s = Subtype.val) :
    IsEvenlyCovered p b (p ⁻¹' {b}) := by
  have hd : DiscreteTopology (p ⁻¹' {b}) :=
    (hp.isLocalHomeomorphOn.isDiscrete_of_image
      ((Set.subsingleton_singleton (a := b)).isDiscrete.mono (image_preimage_subset p {b}))).1
  let a₀ : D := ⟨b, hb⟩
  let s (e : p ⁻¹' {b}) : C(D, E) := (hs a₀ e e.property).choose
  have hs₀ (e : p ⁻¹' {b}) : s e a₀ = e := (hs a₀ e e.property).choose_spec.1.1
  have hps (e : p ⁻¹' {b}) : p ∘ s e = Subtype.val := (hs a₀ e e.property).choose_spec.1.2
  let F : D × (p ⁻¹' {b}) → (p ⁻¹' D) :=
    fun ae => ⟨s ae.2 ae.1, by change (p ∘ s ae.2) ae.1 ∈ D; rw [hps]; exact ae.1.2⟩
  have hF (a : D) (e : p ⁻¹' {b}) : p (F (a, e)).val = a.val := congr_fun (hps e) a
  have hcont : Continuous F := continuous_prod_of_discrete_right.mpr fun e =>
    (s e).continuous.subtype_mk _
  have hopen : IsOpenMap F := by
    apply isOpenMap_prod_of_discrete_right.mpr
    intro e O hO
    have hsec : IsOpenEmbedding (s e) :=
      hp.isOpenEmbedding_of_comp ((hps e).symm ▸ hD.isOpenEmbedding_subtypeVal) (s e).continuous
    have himage : Subtype.val ⁻¹' ((s e) '' O) = (fun a => F (a, e)) '' O := by
      ext z
      constructor
      · rintro ⟨a, ha, hz⟩
        exact ⟨a, ha, Subtype.ext hz⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨a, ha, rfl⟩
    rw [← himage]
    exact (hsec.isOpenMap O hO).preimage continuous_subtype_val
  have hinj : Injective F := by
    rintro ⟨a, e⟩ ⟨a', e'⟩ heq
    have haa : a = a' := Subtype.ext ((hF a e).symm.trans (heq ▸ hF a' e'))
    subst a'
    have hv : s e a = s e' a := congrArg Subtype.val heq
    have hu := (hs a (s e a) (hF a e)).choose_spec.2
    have hss : s e = s e' :=
      (hu (s e) ⟨rfl, hps e⟩).trans (hu (s e') ⟨hv.symm, hps e'⟩).symm
    exact Prod.ext rfl (Subtype.ext ((hs₀ e).symm.trans (hss ▸ hs₀ e')))
  have hsurj : Surjective F := by
    intro z
    let a : D := ⟨p z, z.property⟩
    obtain ⟨t, ⟨hta, hpt⟩, _⟩ := hs a z rfl
    let e : p ⁻¹' {b} := ⟨t a₀, congr_fun hpt a₀⟩
    have hst := (hs a₀ e e.property).choose_spec.2 t ⟨rfl, hpt⟩
    exact ⟨(a, e), Subtype.ext ((congrArg (fun f : C(D, E) => f a) hst).symm.trans hta)⟩
  let H := (IsHomeomorph.homeomorph F ⟨hcont, hopen, hinj, hsurj⟩).symm
  refine ⟨hd, D, hb, hD, hD.preimage hp.continuous, H, fun e => ?_⟩
  exact (hF (H e).1 (H e).2).symm.trans
    (congrArg (fun z : p ⁻¹' D => p z) (H.symm_apply_apply e))

theorem covering_comp : covering_comp_type := by
  intro E B A _ _ _ p q hb hp hq x
  let := locallyPathConnected_of_basis hb
  obtain ⟨D, hD, hx, _, hsc⟩ := hb x univ isOpen_univ trivial
  let : SimplyConnectedSpace D := hsc
  let : LocallyPathConnectedSpace D := hD.locallyPathConnectedSpace
  apply evenlyCovered_of_sections (hq.isLocalHomeomorph.comp hp.isLocalHomeomorph) hD hx
  intro a e he
  obtain ⟨t, ⟨ht₀, htq⟩, htu⟩ :=
    hq.existsUnique_continuousMap_lifts ⟨Subtype.val, continuous_subtype_val⟩ a (p e) he
  obtain ⟨s, ⟨hs₀, hsp⟩, hsu⟩ := hp.existsUnique_continuousMap_lifts t a e ht₀.symm
  refine ⟨s, ⟨hs₀, ?_⟩, ?_⟩
  · rw [comp_assoc, hsp]
    exact htq
  · rintro s' ⟨he', hp'⟩
    let t' : C(D, B) := (⟨p, hp.continuous⟩ : C(E, B)).comp s'
    have ht' : t' = t := htu t' ⟨congrArg p he', hp'⟩
    exact hsu s' ⟨he', congrArg (fun f : C(D, B) => (f : D → B)) ht'⟩

private theorem openEmbedding_basis {i : E → B} (hi : IsOpenEmbedding i)
    (hb : SimplyConnectedBasis B) : SimplyConnectedBasis E := by
  intro x V hV hx
  obtain ⟨D, hD, hxD, hDV, hsc⟩ := hb (i x) (i '' V) (hi.isOpenMap V hV) (mem_image_of_mem i hx)
  refine ⟨i ⁻¹' D, hD.preimage hi.continuous, hxD, ?_, ?_⟩
  · intro y hy
    obtain ⟨z, hz, he⟩ := hDV hy
    rwa [← hi.injective he]
  · have hsub : D ⊆ range i := hDV.trans (image_subset_range ..)
    exact (hi.isEmbedding.isSimplyConnected_image.mp
      ((image_preimage_eq_of_subset hsub).symm ▸ hsc))

private theorem connectedComponent_cover (hb : SimplyConnectedBasis B)
    [ConnectedSpace B] (hp : IsCoveringMap p) (e : E) :
    Surjective (fun x : connectedComponent e => p x) ∧
      IsCoveringMap (fun x : connectedComponent e => p x) := by
  let := locallyPathConnected_of_basis hb
  let : PathConnectedSpace B := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  let S := connectedComponent e
  have sectionOver {D : Set B} (hD : IsOpen D) (hsc : IsSimplyConnected D)
      (a : D) (z : E) (hz : p z = a) :
      ∃! s : C(D, E), s a = z ∧ p ∘ s = Subtype.val := by
    let : SimplyConnectedSpace D := hsc
    let : LocallyPathConnectedSpace D := hD.locallyPathConnectedSpace
    exact hp.existsUnique_continuousMap_lifts ⟨Subtype.val, continuous_subtype_val⟩ a z hz
  have stays {D : Set B} (hsc : IsSimplyConnected D) (s : C(D, E))
      (a : D) (ha : s a ∈ S) (d : D) : s d ∈ S := by
    have hpre : IsPreconnected (range s) := by
      let : SimplyConnectedSpace D := hsc
      exact isPreconnected_range s.continuous
    have heq : connectedComponent (s a) = S := (connectedComponent_eq ha).symm
    exact heq ▸ hpre.subset_connectedComponent (mem_range_self a) (mem_range_self d)
  have ho : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    obtain ⟨D, hD, hza, _, hsc⟩ := hb (p z) univ isOpen_univ trivial
    let a : D := ⟨p z, hza⟩
    obtain ⟨s, ⟨hsa, hps⟩, _⟩ := sectionOver hD hsc a z rfl
    have hse : IsOpenEmbedding s :=
      hp.isLocalHomeomorph.isOpenEmbedding_of_comp (hps.symm ▸ hD.isOpenEmbedding_subtypeVal)
        s.continuous
    exact mem_of_superset ((hse.isOpenMap univ isOpen_univ).mem_nhds ⟨a, trivial, hsa⟩)
      (fun _ ⟨d, _, hd⟩ => hd ▸ stays hsc s a (hsa.symm ▸ hz) d)
  refine ⟨?_, fun b => ?_⟩
  · intro b
    obtain ⟨z, hz⟩ := hp.comp_subtypeVal_pathComponent_surjective e b
    exact ⟨⟨z, pathComponent_subset_component e z.property⟩, hz⟩
  · obtain ⟨D, hD, hba, _, hsc⟩ := hb b univ isOpen_univ trivial
    apply evenlyCovered_of_sections (hp.isLocalHomeomorph.comp
      ho.isOpenEmbedding_subtypeVal.isLocalHomeomorph) hD hba
    intro a z hz
    obtain ⟨s, ⟨hsa, hps⟩, hu⟩ := sectionOver hD hsc a z hz
    let g : C(D, S) := ⟨fun d => ⟨s d, stays hsc s a (hsa.symm ▸ z.property) d⟩,
      s.continuous.subtype_mk _⟩
    refine ⟨g, ⟨Subtype.ext hsa, hps⟩, ?_⟩
    rintro k ⟨hk, hpk⟩
    let k' : C(D, E) := ⟨fun d => (k d).val, continuous_subtype_val.comp k.continuous⟩
    have hk' := hu k' ⟨congrArg Subtype.val hk, hpk⟩
    exact ContinuousMap.ext (fun d => Subtype.ext (congrArg (fun f : C(D, E) => f d) hk'))

theorem covering_component : covering_component_type := by
  intro E B _ _ p hb hp D hD hc e he
  let S := p ⁻¹' D
  let e₀ : S := ⟨e, he⟩
  let : ConnectedSpace D := isConnected_iff_connectedSpace.mp hc
  obtain ⟨hs, hcov⟩ := connectedComponent_cover
    (openEmbedding_basis hD.isOpenEmbedding_subtypeVal hb) (hp.restrictPreimage D) e₀
  let W := connectedComponentIn S e
  let F : connectedComponent e₀ ≃ₜ W :=
    IsEmbedding.subtypeVal.homeomorphImage _ |>.trans
      (.setCongr (connectedComponentIn_eq_image (show e ∈ S from he)).symm)
  let hm : MapsTo p W D := fun _ hz => connectedComponentIn_subset S e hz
  have heq : (fun z : connectedComponent e₀ => D.restrictPreimage p z.val) =
      hm.restrict p W D ∘ F := rfl
  rw [heq] at hs hcov
  exact ⟨hm, hs.of_comp, (IsCoveringMap.comp_homeomorph_iff F).mp hcov⟩

end Topology


section Charts

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {CX : Set (PartialEquiv X ℂ)} {CY : Set (PartialEquiv Y ℂ)}
  {CZ : Set (PartialEquiv Z ℂ)}

omit [TopologicalSpace X] in
private theorem chart_self {c : PartialEquiv X ℂ} (ho : IsOpen c.target)
    {z : ℂ} (hz : z ∈ c.target) : DifferentiableAt ℂ (c ∘ c.symm) z := by
  apply differentiableAt_id.congr_of_eventuallyEq
  filter_upwards [ho.mem_nhds hz] with w hw using c.right_inv hw

theorem plane_atlas : plane_atlas_type := by
  refine ⟨fun x => ⟨PartialEquiv.refl ℂ, rfl, trivial⟩, ?_, ?_⟩
  · intro c hc
    have : c = PartialEquiv.refl ℂ := hc
    subst c
    exact ⟨isOpen_univ, isOpen_univ, continuous_id.continuousOn, continuous_id.continuousOn⟩
  · intro c hc d hd z hz
    have : c = PartialEquiv.refl ℂ := hc
    have : d = PartialEquiv.refl ℂ := hd
    subst c d
    exact differentiableAt_id

open D12Complex in
theorem sphere_atlas : sphere_atlas_type := by
  have chart {c : PartialEquiv RiemannSphere ℂ}
      (hc : IsOpen c.source ∧ IsOpen c.target ∧
        ∃ e : PartialHomeomorph RiemannSphere ℂ, e.toPartialEquiv = c) :
      IsOpen c.source ∧ IsOpen c.target ∧ ContinuousOn c c.source ∧
        ContinuousOn c.symm c.target := by
    obtain ⟨hs, ht, e, rfl⟩ := hc
    exact ⟨hs, ht, e.continuousOn_toFun, e.continuousOn_invFun⟩
  have hF := chart finiteChart_homeomorph
  have hI := chart infinityChart_homeomorph
  refine ⟨?_, ?_, ?_⟩
  · intro x
    by_cases hx : x = sphereInfty
    · refine ⟨infinityChart, by simp [Specs.YeChenExp.Geometry.sphereCharts], ?_⟩
      subst x
      exact fun h => OnePoint.coe_ne_infty (0 : ℂ) h.symm
    · exact ⟨finiteChart, by simp [Specs.YeChenExp.Geometry.sphereCharts], hx⟩
  · intro c hc
    have h : c = finiteChart ∨ c = infinityChart := by simpa [sphereCharts,
      Specs.YeChenExp.Geometry.sphereCharts] using hc
    rcases h with rfl | rfl
    · exact hF
    · exact hI
  · intro c hc d hd z hz
    have hc' : c = finiteChart ∨ c = infinityChart := by simpa [sphereCharts,
      Specs.YeChenExp.Geometry.sphereCharts] using hc
    have hd' : d = finiteChart ∨ d = infinityChart := by simpa [sphereCharts,
      Specs.YeChenExp.Geometry.sphereCharts] using hd
    rcases hc' with rfl | rfl <;> rcases hd' with rfl | rfl
    · exact chart_self hF.2.1 hz.1
    · have hn : z ≠ 0 := by
        have h := sphere_chart_overlap.1
        rw [h] at hz
        exact hz
      exact sphere_chart_transition_biholomorphic.1.2 z hn
    · have hn : z ≠ 0 := by
        have h := sphere_chart_overlap.2
        rw [h] at hz
        exact hz
      exact sphere_chart_transition_biholomorphic.2.1.2 z hn
    · exact chart_self hI.2.1 hz.1

private def coordinateRegion (c : PartialEquiv X ℂ) (d : PartialEquiv Y ℂ)
    (U : Set X) (f : X → Y) : Set ℂ :=
  c.target ∩ c.symm ⁻¹' (U ∩ f ⁻¹' d.source)

private theorem isOpen_coordinateRegion (hX : ComplexAtlas CX) (hY : ComplexAtlas CY)
    {c : PartialEquiv X ℂ} {d : PartialEquiv Y ℂ} (hc : c ∈ CX) (hd : d ∈ CY)
    {U : Set X} (hU : IsOpen U) {f : X → Y} (hf : ContinuousOn f U) :
    IsOpen (coordinateRegion c d U f) :=
  (hX.2.1 c hc).2.2.2.isOpen_inter_preimage (hX.2.1 c hc).2.1
    (hf.isOpen_inter_preimage hU (hY.2.1 d hd).1)

private theorem holomorphic_of_coordinates (hX : ComplexAtlas CX) (hY : ComplexAtlas CY)
    {U : Set X} {f : X → Y} (hU : IsOpen U) (hf : ContinuousOn f U)
    (h : ∀ c ∈ CX, ∀ d ∈ CY, ∀ z ∈ coordinateRegion c d U f,
      DifferentiableAt ℂ (d ∘ f ∘ c.symm) z) : HolomorphicInChartsOn CX CY U f := by
  refine ⟨hU, hf, fun x hx => ?_⟩
  obtain ⟨c, hc, hxc⟩ := hX.1 x
  obtain ⟨d, hd, hxd⟩ := hY.1 (f x)
  refine ⟨c, hc, d, hd, hxc, hxd, coordinateRegion c d U f, ?_, ?_, inter_subset_left,
    fun _ hw => hw.2.2, isOpen_coordinateRegion hX hY hc hd hU hf, h c hc d hd⟩
  · exact ⟨c.map_source hxc, by rw [mem_preimage, c.left_inv hxc]; exact ⟨hx, hxd⟩⟩
  · exact fun w hw => ⟨hw.2.1, c.map_target hw.1⟩

private theorem holomorphic_coordinates (hX : ComplexAtlas CX) (hY : ComplexAtlas CY)
    {U : Set X} {f : X → Y} (hf : HolomorphicInChartsOn CX CY U f)
    {c : PartialEquiv X ℂ} {d : PartialEquiv Y ℂ} (hc : c ∈ CX) (hd : d ∈ CY)
    {z : ℂ} (hz : z ∈ coordinateRegion c d U f) :
    DifferentiableAt ℂ (d ∘ f ∘ c.symm) z := by
  let x := c.symm z
  obtain ⟨a, ha, b, hb, hxa, hfb, W, hzW, _, hWt, hWb, ho, hhol⟩ := hf.2.2 x hz.2.1
  have h₁ := hX.2.2 c hc a ha z ⟨hz.1, hxa⟩
  have h₂ := hhol (a x) hzW
  have h₃ : DifferentiableAt ℂ (d ∘ b.symm) (b (f x)) :=
    hY.2.2 b hb d hd _ ⟨b.map_source hfb, by rw [mem_preimage, b.left_inv hfb]; exact hz.2.2⟩
  have h₂₁ := h₂.comp z h₁
  have hv : (b ∘ f ∘ a.symm) ((a ∘ c.symm) z) = b (f x) := by
    simp only [comp_apply, show c.symm z = x from rfl, a.left_inv hxa]
  have hder := (hv ▸ h₃).comp z h₂₁
  apply hder.congr_of_eventuallyEq
  have hW : ∀ᶠ w in 𝓝 z, a (c.symm w) ∈ W :=
    (h₁.continuousAt.tendsto (ho.mem_nhds hzW))
  have haopen := (hX.2.1 c hc).2.2.2.isOpen_inter_preimage
    (hX.2.1 c hc).2.1 (hX.2.1 a ha).1
  filter_upwards [hW, haopen.mem_nhds (show z ∈ c.target ∩ c.symm ⁻¹' a.source from
    ⟨hz.1, hxa⟩)] with w hw hwa
  have hbW : f (a.symm (a (c.symm w))) ∈ b.source := hWb hw
  change d (f (c.symm w)) = d (b.symm (b (f (a.symm (a (c.symm w))))))
  rw [b.left_inv hbW, a.left_inv hwa.2]

private theorem chart_basis (hX : ComplexAtlas CX) : SimplyConnectedBasis X := by
  intro x V hV hx
  obtain ⟨c, hc, hxc⟩ := hX.1 x
  obtain ⟨hs, ht, hcont, hsymm⟩ := hX.2.1 c hc
  have hO := hsymm.isOpen_inter_preimage ht hV
  have hxO : c x ∈ c.target ∩ c.symm ⁻¹' V :=
    ⟨c.map_source hxc, by rw [mem_preimage, c.left_inv hxc]; exact hx⟩
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_ball.mem_iff.mp (hO.mem_nhds hxO)
  let D := Metric.ball (c x) r
  let W := c.source ∩ c ⁻¹' D
  have hDt : D ⊆ c.target := hball.trans inter_subset_left
  refine ⟨W, hcont.isOpen_inter_preimage hs Metric.isOpen_ball,
    ⟨hxc, Metric.mem_ball_self hr⟩, ?_, ?_⟩
  · intro y hy
    have hh := (hball hy.2).2
    rwa [mem_preimage, c.left_inv hy.1] at hh
  · let H : W ≃ₜ D :=
      { toFun := fun y => ⟨c y, y.2.2⟩
        invFun := fun z => ⟨c.symm z, c.map_target (hDt z.2), by change c (c.symm z) ∈ D; rw [c.right_inv (hDt z.2)]; exact z.2⟩
        left_inv := fun y => Subtype.ext (c.left_inv y.2.1)
        right_inv := fun z => Subtype.ext (c.right_inv (hDt z.2))
        continuous_toFun := (continuousOn_iff_continuous_domRestrict.mp
          (hcont.mono inter_subset_left)).subtype_mk _
        continuous_invFun := (continuousOn_iff_continuous_domRestrict.mp
          (hsymm.mono hDt)).subtype_mk _ }
    let : ContractibleSpace D := (convex_ball (c x) r).contractibleSpace
      ⟨c x, Metric.mem_ball_self hr⟩
    exact H.toHomotopyEquiv.simplyConnectedSpace_iff.mpr inferInstance

private theorem holomorphic_mono (hX : ComplexAtlas CX) (hY : ComplexAtlas CY)
    {D U : Set X} {f : X → Y} (hf : HolomorphicInChartsOn CX CY U f)
    (hD : IsOpen D) (hDU : D ⊆ U) : HolomorphicInChartsOn CX CY D f := by
  refine holomorphic_of_coordinates hX hY hD (hf.2.1.mono hDU) ?_
  intro c hc d hd z hz
  exact holomorphic_coordinates hX hY hf hc hd ⟨hz.1, hDU hz.2.1, hz.2.2⟩

private theorem holomorphic_id (hX : ComplexAtlas CX) {U : Set X} (hU : IsOpen U) :
    HolomorphicInChartsOn CX CX U id := by
  refine holomorphic_of_coordinates hX hX hU continuous_id.continuousOn ?_
  intro c hc d hd z hz
  exact hX.2.2 c hc d hd z ⟨hz.1, hz.2.2⟩

private theorem holomorphic_comp (hX : ComplexAtlas CX) (hY : ComplexAtlas CY)
    (hZ : ComplexAtlas CZ) {D : Set X} {U : Set Y} {f : X → Y} {g : Y → Z}
    (hf : HolomorphicInChartsOn CX CY D f) (hg : HolomorphicInChartsOn CY CZ U g)
    (hm : MapsTo f D U) : HolomorphicInChartsOn CX CZ D (g ∘ f) := by
  refine holomorphic_of_coordinates hX hZ hf.1 (hg.2.1.comp hf.2.1 hm) ?_
  intro c hc d hd z hz
  obtain ⟨b, hb, hfb⟩ := hY.1 (f (c.symm z))
  have hw : z ∈ coordinateRegion c b D f := ⟨hz.1, hz.2.1, hfb⟩
  have h₁ := holomorphic_coordinates hX hY hf hc hb hw
  have h₂ := holomorphic_coordinates hY hZ hg hb hd
    (show b (f (c.symm z)) ∈ coordinateRegion b d U g from
      ⟨b.map_source hfb, by rw [mem_preimage, b.left_inv hfb]; exact ⟨hm hz.2.1, hz.2.2⟩⟩)
  apply (h₂.comp z h₁).congr_of_eventuallyEq
  filter_upwards [(isOpen_coordinateRegion hX hY hc hb hf.1 hf.2.1).mem_nhds hw] with w hw
  change d (g (f (c.symm w))) = d (g (b.symm (b (f (c.symm w)))))
  rw [b.left_inv hw.2.2]

private theorem holomorphic_of_local (hX : ComplexAtlas CX) (hY : ComplexAtlas CY)
    {D : Set X} {f : X → Y} (hD : IsOpen D) (hf : ContinuousOn f D)
    (hl : ∀ x ∈ D, ∃ W : Set X, ∃ g : X → Y,
      x ∈ W ∧ HolomorphicInChartsOn CX CY W g ∧ EqOn f g W) :
    HolomorphicInChartsOn CX CY D f := by
  refine holomorphic_of_coordinates hX hY hD hf ?_
  intro c hc d hd z hz
  obtain ⟨W, g, hzW, hg, he⟩ := hl (c.symm z) hz.2.1
  have hzr : z ∈ coordinateRegion c d W g := ⟨hz.1, hzW, by change g (c.symm z) ∈ d.source; rw [← he hzW]; exact hz.2.2⟩
  apply (holomorphic_coordinates hX hY hg hc hd hzr).congr_of_eventuallyEq
  filter_upwards [(isOpen_coordinateRegion hX hY hc hd hg.1 hg.2.1).mem_nhds hzr] with w hw
  exact congrArg d (he hw.2.1)

theorem holomorphic_lift : holomorphic_lift_type := by
  intro X Y Z _ _ _ CX CY CZ hX hY hZ D U V p f g hp hf hg hm he
  refine holomorphic_of_local hX hY hf.1 hg ?_
  intro x hx
  obtain ⟨W, T, k, hxW, hW, _, _, hpW, _, hk, _, hhol⟩ := hp.2.2.2 (g x) (hm hx)
  let N := D ∩ g ⁻¹' W
  have hN := hg.isOpen_inter_preimage hf.1 hW
  have hft : MapsTo f N T := fun y hy => he hy.1 ▸ hpW hy.2
  refine ⟨N, k ∘ f, ⟨hx, hxW⟩,
    holomorphic_comp hX hZ hY (holomorphic_mono hX hZ hf hN inter_subset_left) hhol hft, ?_⟩
  intro y hy
  exact (hk hy.2).symm.trans (congrArg k (he hy.1))

theorem lift_unique : lift_unique_type := by
  intro X Y Z _ _ _ CY CZ D U V p f g k a hp hD hg hgm hk hkm hg' hk' ha he
  obtain ⟨hm, _, hcov⟩ := hp.2.2.1
  let G : D → U := hgm.restrict g D U
  let K : D → U := hkm.restrict k D U
  have hG : Continuous G := (continuousOn_iff_continuous_domRestrict.mp hg).subtype_mk _
  have hK : Continuous K := (continuousOn_iff_continuous_domRestrict.mp hk).subtype_mk _
  have : PreconnectedSpace D := isPreconnected_iff_preconnectedSpace.mp hD
  have hc : hm.restrict p U V ∘ G = hm.restrict p U V ∘ K := by
    funext x
    exact Subtype.ext ((hg' x.2).trans (hk' x.2).symm)
  have hh := hcov.eq_of_comp_eq hG hK hc ⟨a, ha⟩ (Subtype.ext he)
  exact fun x hx => congrArg (fun L : D → U => (L ⟨x, hx⟩).val) hh

theorem pointed_holomorphic_lift : pointed_holomorphic_lift_type := by
  classical
  intro X Y Z _ _ _ CX CY CZ hX hY hZ D U V p f a e hsc hp hf hfm ha hu he
  obtain ⟨hm, _, hcov⟩ := hp.2.2.1
  let P := hm.restrict p U V
  let F : C(D, V) := ⟨hfm.restrict f D V,
    (continuousOn_iff_continuous_domRestrict.mp hf.2.1).subtype_mk _⟩
  let : SimplyConnectedSpace D := hsc
  let := locallyPathConnected_of_basis (openEmbedding_basis hf.1.isOpenEmbedding_subtypeVal
    (chart_basis hX))
  obtain ⟨G, ⟨hG₀, hPG⟩, _⟩ :=
    hcov.existsUnique_continuousMap_lifts F ⟨a, ha⟩ ⟨e, hu⟩ (Subtype.ext he)
  let g (x : X) : Y := if h : x ∈ D then (G ⟨x, h⟩).val else e
  have hgr (x : D) : g x.val = (G x).val := by simp [g, x.property]
  have hgc : ContinuousOn g D := continuousOn_iff_continuous_domRestrict.mpr
    ((continuous_subtype_val.comp G.continuous).congr (fun x => (hgr x).symm))
  have hgm : MapsTo g D U := fun x hx => hgr ⟨x, hx⟩ ▸ (G ⟨x, hx⟩).property
  have hga : g a = e := (hgr ⟨a, ha⟩).trans (congrArg Subtype.val hG₀)
  have hgp : EqOn (p ∘ g) f D := by
    intro x hx
    change p (g x) = f x
    rw [hgr ⟨x, hx⟩]
    exact congrArg Subtype.val (congr_fun hPG ⟨x, hx⟩)
  exact ⟨g, holomorphic_lift hX hY hZ hp hf hgc hgm hgp, hgm, hga, hgp,
    fun k hkc hkm hka hkp =>
      lift_unique hp hsc.isPathConnected.isConnected.2 hkc hkm hgc hgm
        hkp hgp ha (hka.trans hga.symm)⟩

theorem holomorphic_sheet : holomorphic_sheet_type := by
  intro Y Z _ _ CY CZ hY hZ D V U p a e hp hD hsc hDV ha he hp₀
  obtain ⟨g, hg, hgm, hg₀, hpg, _⟩ :=
    pointed_holomorphic_lift hZ hY hZ hsc hp (holomorphic_id hZ hD) hDV ha he hp₀
  obtain ⟨hm, _, hcov⟩ := hp.2.2.1
  let G : D → U := hgm.restrict g D U
  let inc : D → V := inclusion hDV
  have hi : IsOpenEmbedding inc :=
    IsOpenEmbedding.of_comp inc hp.1.isOpenEmbedding_subtypeVal hD.isOpenEmbedding_subtypeVal
  have heq : hm.restrict p U V ∘ G = inc := by
    funext z
    exact Subtype.ext (hpg z.2)
  have hG : IsOpenEmbedding G :=
    hcov.isLocalHomeomorph.isOpenEmbedding_of_comp (heq.symm ▸ hi)
      ((continuousOn_iff_continuous_domRestrict.mp hg.2.1).subtype_mk _)
  have hE := hp.2.1.1.isOpenEmbedding_subtypeVal.comp hG
  refine ⟨g '' D, g, ?_, ?_, hg₀, hg, fun _ hx => mem_image_of_mem g hx, ?_, ?_, hpg⟩
  · have hImage : range (Subtype.val ∘ G) = g '' D := by
      ext z
      exact ⟨fun ⟨x, hx⟩ => ⟨x, x.2, hx⟩, fun ⟨x, hx, heq⟩ => ⟨⟨x, hx⟩, heq⟩⟩
    rw [← hImage, ← image_univ]
    exact hE.isOpenMap univ isOpen_univ
  · rintro y ⟨z, hz, rfl⟩
    exact hgm hz
  · rintro y ⟨z, hz, rfl⟩
    have hh : p (g z) = z := hpg hz
    rwa [hh]
  · rintro y ⟨z, hz, rfl⟩
    exact congrArg g (hpg hz)

private theorem cover_of_open_restriction (hY : ComplexAtlas CY) (hZ : ComplexAtlas CZ)
    {U S : Set Y} {V D : Set Z} {p : Y → Z}
    (hp : IsHolomorphicCover CY CZ U V p) (hS : IsOpen S) (hSU : S ⊆ U)
    (hD : IsOpen D) (hm : MapsTo p S D) (hs : Surjective (hm.restrict p S D))
    (hc : IsCoveringMap (hm.restrict p S D)) : IsHolomorphicCover CY CZ S D p := by
  refine ⟨hD, holomorphic_mono hY hZ hp.2.1 hS hSU, ⟨hm, hs, hc⟩, ?_⟩
  intro x hx
  obtain ⟨W, T, g, hxW, hW, hWU, _, hpW, hgT, hgl, hgr, hg⟩ := hp.2.2.2 x (hSU hx)
  let W' := W ∩ S
  let T' := T ∩ g ⁻¹' S
  have hT' := hg.2.1.isOpen_inter_preimage hg.1 hS
  refine ⟨W', T', g, ⟨hxW, hx⟩, hW.inter hS, inter_subset_right, ?_, ?_, ?_,
    hgl.mono inter_subset_left, hgr.mono inter_subset_left,
    holomorphic_mono hZ hY hg hT' inter_subset_left⟩
  · intro z hz
    exact (hgr hz.1) ▸ hm hz.2
  · intro w hw
    refine ⟨hpW hw.1, ?_⟩
    change g (p w) ∈ S
    rw [hgl hw.1]
    exact hw.2
  · exact fun z hz => ⟨hgT hz.1, hz.2⟩

theorem holomorphic_cover_restrict : holomorphic_cover_restrict_type := by
  intro Y Z _ _ CY CZ hY hZ D V U p hp hD hDV
  obtain ⟨hm, hs, hc⟩ := hp.2.2.1
  let P := hm.restrict p U V
  let D' : Set V := Subtype.val ⁻¹' D
  let S := U ∩ p ⁻¹' D
  let F : (P ⁻¹' D') ≃ₜ S :=
    IsEmbedding.subtypeVal.homeomorphImage _ |>.trans (.setCongr (by ext; simp [P, D', S, and_comm]))
  let H : D' ≃ₜ D :=
    IsEmbedding.subtypeVal.homeomorphOfSubsetRange (by simpa using hDV)
  let hPD : MapsTo p S D := fun _ hz => hz.2
  have heq : H ∘ D'.restrictPreimage P = hPD.restrict p S D ∘ F := rfl
  have hcov := (hc.restrictPreimage D').homeomorph_comp H
  rw [heq] at hcov
  apply cover_of_open_restriction hY hZ hp
    (hp.2.1.2.1.isOpen_inter_preimage hp.2.1.1 hD) inter_subset_left hD hPD
  · intro z
    obtain ⟨y, hy⟩ := hs (inclusion hDV z)
    have hyv : p y = z := congrArg Subtype.val hy
    have hy' : y ∈ P ⁻¹' D' := by change p y ∈ D; rw [hyv]; exact z.property
    exact ⟨F ⟨y, hy'⟩, Subtype.ext hyv⟩
  · exact (IsCoveringMap.comp_homeomorph_iff F).mp hcov

theorem holomorphic_cover_component : holomorphic_cover_component_type := by
  intro Y Z _ _ CY CZ hY hZ D V U p e hp hD hconn hDV he hpe
  obtain ⟨hm, _, hcov⟩ := hp.2.2.1
  let P := hm.restrict p U V
  let D' : Set V := Subtype.val ⁻¹' D
  let S := U ∩ p ⁻¹' D
  let W := connectedComponentIn S e
  let e' : U := ⟨e, he⟩
  let W' := connectedComponentIn (P ⁻¹' D') e'
  let H : D' ≃ₜ D :=
    IsEmbedding.subtypeVal.homeomorphOfSubsetRange (by simpa using hDV)
  have hconn' : IsConnected D' := by
    let : ConnectedSpace D := isConnected_iff_connectedSpace.mp hconn
    exact isConnected_iff_connectedSpace.mpr (H.connectedSpace_iff.mpr inferInstance)
  obtain ⟨hPD, hsurj, hc⟩ := covering_component
    (openEmbedding_basis hp.1.isOpenEmbedding_subtypeVal (chart_basis hZ)) hcov D'
    (hD.preimage continuous_subtype_val) hconn' e' hpe
  have hS : Subtype.val '' (P ⁻¹' D') = S := by ext; simp [P, D', S, and_comm]
  have he' : e' ∈ P ⁻¹' D' := hpe
  have hW : Subtype.val '' W' = W := by
    refine subset_antisymm ?_ ?_
    · have hh := continuous_subtype_val.continuousOn.image_connectedComponentIn_subset he'
      rwa [hS] at hh
    · have hwU : W ⊆ U := (connectedComponentIn_subset S e).trans inter_subset_left
      have hwIm : Subtype.val '' ((Subtype.val : U → Y) ⁻¹' W) = W := by
        rw [Subtype.image_preimage_coe, inter_eq_right.mpr hwU]
      have hpre : IsPreconnected ((Subtype.val : U → Y) ⁻¹' W) :=
        IsInducing.subtypeVal.isPreconnected_image.mp (hwIm.symm ▸ isPreconnected_connectedComponentIn)
      have hsub : (Subtype.val : U → Y) ⁻¹' W ⊆ P ⁻¹' D' :=
        fun z hz => (connectedComponentIn_subset S e hz).2
      exact hwIm ▸ image_mono (hpre.subset_connectedComponentIn
        (show e' ∈ Subtype.val ⁻¹' W from mem_connectedComponentIn ⟨he, hpe⟩) hsub)
  let F : W' ≃ₜ W :=
    IsEmbedding.subtypeVal.homeomorphImage _ |>.trans (.setCongr hW)
  let hWD : MapsTo p W D := fun _ hz => (connectedComponentIn_subset S e hz).2
  have heq : H ∘ hPD.restrict P W' D' = hWD.restrict p W D ∘ F := rfl
  have hc' := hc.homeomorph_comp H
  have hs' := H.surjective.comp hsurj
  rw [heq] at hc' hs'
  let := locallyPathConnected_of_basis (chart_basis hY)
  have hSopen := hp.2.1.2.1.isOpen_inter_preimage hp.2.1.1 hD
  exact cover_of_open_restriction hY hZ hp (hSopen.connectedComponentIn)
    ((connectedComponentIn_subset S e).trans inter_subset_left) hD hWD
    hs'.of_comp ((IsCoveringMap.comp_homeomorph_iff F).mp hc')

theorem holomorphic_cover_comp : holomorphic_cover_comp_type := by
  intro X Y Z _ _ _ CX CY CZ hX hY hZ D U V p q hp hq
  obtain ⟨_, hph, ⟨hpm, hps, hpc⟩, hpi⟩ := hp
  obtain ⟨hV, hqh, ⟨hqm, hqs, hqc⟩, hqi⟩ := hq
  refine ⟨hV, holomorphic_comp hX hY hZ hph hqh hpm, ⟨hqm.comp hpm, hqs.comp hps,
    show IsCoveringMap (hqm.restrict q U V ∘ hpm.restrict p D U) from
      covering_comp (openEmbedding_basis hV.isOpenEmbedding_subtypeVal (chart_basis hZ)) hpc hqc⟩, ?_⟩
  intro x hx
  obtain ⟨W, T, g, hxW, hW, hWD, _, hpW, hgT, hgl, hgr, hg⟩ := hpi x hx
  obtain ⟨S, R, k, hpS, hS, _, hRV, hqS, hkR, hkl, hkr, hk⟩ := hqi (p x) (hpm hx)
  let W' := W ∩ p ⁻¹' S
  let R' := R ∩ k ⁻¹' T
  have hW' := (hph.2.1.mono hWD).isOpen_inter_preimage hW hS
  have hR' := hk.2.1.isOpen_inter_preimage hk.1 hg.1
  refine ⟨W', R', g ∘ k, ⟨hxW, hpS⟩, hW', fun _ hw => hWD hw.1, fun _ hr => hRV hr.1,
    ?_, ?_, ?_, ?_,
    holomorphic_comp hZ hY hX (holomorphic_mono hZ hY hk hR' inter_subset_left) hg (fun _ hr => hr.2)⟩
  · intro w hw
    refine ⟨hqS hw.2, ?_⟩
    change k (q (p w)) ∈ T
    rw [hkl hw.2]
    exact hpW hw.1
  · intro r hr
    refine ⟨hgT hr.2, ?_⟩
    change p (g (k r)) ∈ S
    rw [hgr hr.2]
    exact hkR hr.1
  · intro w hw
    exact (congrArg g (hkl hw.2)).trans (hgl hw.1)
  · intro r hr
    exact (congrArg q (hgr hr.2)).trans (hkr hr.1)

theorem pointed_cover_equivalence : pointed_cover_equivalence_type := by
  intro X Y Z _ _ _ CX CY CZ hX hY hZ U W V p q a b hU hW hp hq ha hb hmark
  obtain ⟨hpm, _, _⟩ := hp.2.2.1
  obtain ⟨hqm, _, _⟩ := hq.2.2.1
  obtain ⟨g, hg, hgm, hga, hgp, hgu⟩ :=
    pointed_holomorphic_lift hX hY hZ hU hq hp.2.1 hpm ha hb hmark.symm
  obtain ⟨k, hk, hkm, hkb, hkq, _⟩ :=
    pointed_holomorphic_lift hY hX hZ hW hp hq.2.1 hqm hb ha hmark
  refine ⟨g, k, hg, hk, hgm, hkm, hga, hkb, ?_, ?_, hgp, hkq, hgu⟩
  · exact lift_unique hp hU.isPathConnected.isConnected.2 (hk.2.1.comp hg.2.1 hgm)
      (hkm.comp hgm) continuous_id.continuousOn (mapsTo_id U)
      (fun _ hx => (hkq (hgm hx)).trans (hgp hx)) (fun _ _ => rfl)
      ha ((congrArg k hga).trans hkb)
  · exact lift_unique hq hW.isPathConnected.isConnected.2 (hg.2.1.comp hk.2.1 hkm)
      (hgm.comp hkm) continuous_id.continuousOn (mapsTo_id W)
      (fun _ hx => (hgp (hkm hx)).trans (hkq hx)) (fun _ _ => rfl)
      hb ((congrArg g hkb).trans hga)

theorem holomorphic_component_sheet : holomorphic_component_sheet_type := by
  intro Y Z _ _ CY CZ hY hZ D V U p e hp hD hsc hDV he hpe
  let W := connectedComponentIn (U ∩ p ⁻¹' D) e
  have heW : e ∈ W := mem_connectedComponentIn ⟨he, hpe⟩
  have hcover := holomorphic_cover_component hY hZ hp hD
    hsc.isPathConnected.isConnected hDV he hpe
  obtain ⟨hpm, _, _⟩ := hcover.2.2.1
  obtain ⟨g, hg, hgm, hge, hpg, _⟩ :=
    pointed_holomorphic_lift hZ hY hZ hsc hcover (holomorphic_id hZ hD)
      (mapsTo_id D) hpe heW rfl
  refine ⟨g, hcover.2.1.1, hg, hge, hgm, hpm, ?_, hpg⟩
  exact lift_unique hcover isPreconnected_connectedComponentIn
    (hg.2.1.comp hcover.2.1.2.1 hpm) (hgm.comp hpm)
    continuous_id.continuousOn (mapsTo_id W)
    (fun _ hx => hpg (hpm hx)) (fun _ _ => rfl) heW hge

end Charts
theorem plane_holomorphic_iff : plane_holomorphic_iff_type := by
  intro U f
  constructor
  · intro hf
    refine ⟨hf.1, fun x hx => ?_⟩
    exact holomorphic_coordinates plane_atlas plane_atlas hf
      (c := PartialEquiv.refl ℂ) (d := PartialEquiv.refl ℂ) rfl rfl
      (z := x) ⟨trivial, hx, trivial⟩
  · intro hf
    refine ⟨hf.1, fun x hx => (hf.2 x hx).continuousAt.continuousWithinAt, ?_⟩
    intro x hx
    exact ⟨PartialEquiv.refl ℂ, rfl, PartialEquiv.refl ℂ, rfl, trivial, trivial, U, hx,
      fun _ hz => ⟨hz, trivial⟩, subset_univ _, fun _ _ => trivial, hf⟩

theorem plane_cover_of_noncritical : plane_cover_of_noncritical_type := by
  intro U V p hV hp hm hs hc
  refine ⟨hV, (plane_holomorphic_iff U p).mpr hp.1, ⟨hm, hs, hc⟩, ?_⟩
  intro x hx
  obtain ⟨W, D, g, hxW, _, hWU, hpair, _, _⟩ :=
    D12Complex.LocalHolomorphicInverse.local_holomorphic_inverse U p x hp.1 hx (hp.2 x hx)
  obtain ⟨hWh, hDh, hpW, hgD, hgl, hgr⟩ := hpair
  refine ⟨W, D, g, hxW, hWh.1, hWU, ?_, hpW, hgD, hgl, hgr,
    (plane_holomorphic_iff D g).mpr hDh⟩
  intro y hy
  exact hgr hy ▸ hm (hWU (hgD hy))

end YeChenExp.Cover

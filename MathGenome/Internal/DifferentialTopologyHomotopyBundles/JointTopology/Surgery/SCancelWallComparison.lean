import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SCancelWallComparison
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCancelGermExtension
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.STraceAtlas
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C3_2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SRoundCompare
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SCancelStepCompare
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SAttachTransport

noncomputable section
namespace JointTopology.Cancellation.StepCompare
open HandleData SurgeryData Set Filter Topology SmoothManifolds Surgery.Remark
universe u v
set_option maxHeartbeats 600000

section Quotient
variable {X : Type*} {Y : Type*} {Z : Type*}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem descend {f : X → Y} {g : X → Z}
    (hf : IsQuotientMap f) (hg : IsQuotientMap g)
    (h : ∀ x y, f x = f y ↔ g x = g y) :
    ∃ e : Y ≃ₜ Z, ∀ x, e (f x) = g x := by
  obtain ⟨a,ha⟩ := hf.surjective.hasRightInverse
  obtain ⟨b,hb⟩ := hg.surjective.hasRightInverse
  have ea : (g ∘ a) ∘ f = g := funext fun x => (h _ _).mp (ha _)
  have eb : (f ∘ b) ∘ g = f := funext fun x => (h _ _).mpr (hb _)
  exact ⟨⟨⟨g ∘ a, f ∘ b, fun y => (congrFun eb (a y)).trans (ha y),
    fun z => (congrFun ea (b z)).trans (hb z)⟩,
    hf.continuous_iff.mpr (ea.symm ▸ hg.continuous : Continuous ((g ∘ a) ∘ f)),
    hg.continuous_iff.mpr (eb.symm ▸ hf.continuous : Continuous ((f ∘ b) ∘ g))⟩,
    congrFun ea⟩
end Quotient

variable {n k q : ℕ} {W Y Z : Body.{u} n} {a : Wall k q → W.X}

theorem quotientComparison (P : Pushout W Y a) (Q : Pushout W Z a)
    (F : W.X ≃ₜ W.X) (G : Handle k q ≃ₜ Handle k q)
    (r : Wall k q ≃ Wall k q)
    (hf : ∀ z, F (a z) = a (r z)) (hg : ∀ z, G (wall z) = wall (r z)) :
    ∃ e : Y.X ≃ₜ Z.X, (∀ x, e (P.old x) = Q.old (F x)) ∧
      ∀ p, e (P.block p) = Q.block (G p) := by
  have cross (x p) : P.old x = P.block p ↔ Q.old (F x) = Q.block (G p) := by
    rw [P.meet,Q.meet]
    constructor
    · rintro ⟨z,rfl,rfl⟩
      exact ⟨r z,(hf z).symm,(hg z).symm⟩
    · rintro ⟨z,ex,ep⟩
      obtain ⟨w,rfl⟩ := r.surjective z
      exact ⟨w,F.injective ((hf w).trans ex),G.injective ((hg w).trans ep)⟩
  have hQ := Q.quotientMap.comp (F.sumCongr G).isQuotientMap
  have h : ∀ x y, Sum.elim P.old P.block x = Sum.elim P.old P.block y ↔
      (Sum.elim Q.old Q.block ∘ F.sumCongr G) x =
      (Sum.elim Q.old Q.block ∘ F.sumCongr G) y := by
    rintro (x|x) (y|y)
    · exact P.oldEmb.injective.eq_iff.trans
        (Q.oldEmb.injective.eq_iff.trans F.injective.eq_iff).symm
    · exact cross x y
    · exact eq_comm.trans ((cross y x).trans eq_comm)
    · exact P.blockEmb.injective.eq_iff.trans
        (Q.blockEmb.injective.eq_iff.trans G.injective.eq_iff).symm
  obtain ⟨e,he⟩ := descend P.quotientMap hQ h
  exact ⟨e, fun x => he (.inl x), fun x => he (.inr x)⟩



variable {d : ℕ} {A M P₁ P₂ : Closed.{u} d}
  {D : Cobordism A M} {E₁ : Cobordism A P₁} {E₂ : Cobordism A P₂}
  {N : Framing M k q}

lemma outgoing_iff (E : Cobordism A P₁) (y : E.W.X) :
    y ∈ range E.outgoing.map ↔
    y ∈ boundary E.W.smooth ∧ y ∉ range E.incoming.map := by
  constructor
  · rintro ⟨p,rfl⟩
    refine ⟨(E.outgoing.incl p).property,?_⟩
    rintro ⟨x,hx⟩
    exact disjoint_left.mp E.separate (show E.outgoing.incl p ∈ range E.incoming.incl from
      ⟨x,Subtype.ext hx⟩) ⟨p,rfl⟩
  · rintro ⟨hy,hn⟩
    have hm : (⟨y,hy⟩ : boundary E.W.smooth) ∈
        range E.incoming.incl ∪ range E.outgoing.incl := by rw [E.cover]; trivial
    rcases hm with ⟨x,hx⟩ | ⟨p,hp⟩
    · exact (hn ⟨x,congrArg Subtype.val hx⟩).elim
    · exact ⟨p,congrArg Subtype.val hp⟩

lemma outgoing_image (e : E₁.W.X ≃ₜ E₂.W.X)
    (hb : ∀ y, e y ∈ boundary E₂.W.smooth ↔ y ∈ boundary E₁.W.smooth)
    (hi : ∀ x, e (E₁.incoming.map x) = E₂.incoming.map x) :
    e '' range E₁.outgoing.map = range E₂.outgoing.map := by
  ext z
  obtain ⟨y,rfl⟩ := e.surjective z
  have h : e y ∈ range E₂.incoming.map ↔ y ∈ range E₁.incoming.map := by
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨x,e.injective ((hi x).trans hx)⟩
    · rintro ⟨x,rfl⟩
      exact ⟨x,(hi x).symm⟩
  rw [e.injective.mem_set_image,outgoing_iff,outgoing_iff,hb,h]

theorem markedHomeomorphism (T₁ : Step D.outgoing E₁.outgoing N)
    (T₂ : Step D.outgoing E₂.outgoing N)
    (h₁ : T₁.glue.old ∘ D.incoming.map = E₁.incoming.map)
    (h₂ : T₂.glue.old ∘ D.incoming.map = E₂.incoming.map) :
    ∃ e : E₁.W.X ≃ₜ E₂.W.X,
      (∀ x, e (T₁.glue.old x) = T₂.glue.old x) ∧
      (∀ p, e (T₁.glue.block p) = T₂.glue.block p) ∧
      e '' range E₁.outgoing.map = range E₂.outgoing.map ∧
      (∀ y, e y ∈ boundary E₂.W.smooth ↔ y ∈ boundary E₁.W.smooth) ∧
      ∀ x, e ∘ T₁.glue.old =ᶠ[𝓝 (D.incoming.map x)] T₂.glue.old := by
  obtain ⟨e,ho,hb⟩ := quotientComparison T₁.glue.toPushout T₂.glue.toPushout
    (.refl _) (.refl _) (.refl _) (fun _ => rfl) (fun _ => rfl)
  have hi (x) : e (E₁.incoming.map x) = E₂.incoming.map x := by
    rw [← h₁,← h₂]; exact ho _
  have hk (x) : e (E₁.outgoing.map (T₁.endMap.keep x)) =
      E₂.outgoing.map (T₂.endMap.keep x) := by rw [T₁.oldEnd,T₂.oldEnd]; exact ho _
  have hn (p) : e (E₁.outgoing.map (T₁.endMap.insert p)) =
      E₂.outgoing.map (T₂.endMap.insert p) := by rw [T₁.newEnd,T₂.newEnd]; exact hb _
  have he : e '' range E₁.outgoing.map = range E₂.outgoing.map := by
    apply Subset.antisymm
    · rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
      obtain ⟨p|p,rfl⟩ := T₁.endMap.quotientMap.surjective x
      · exact ⟨_,(hk p).symm⟩
      · exact ⟨_,(hn p).symm⟩
    · rintro _ ⟨x,rfl⟩
      obtain ⟨p|p,rfl⟩ := T₂.endMap.quotientMap.surjective x
      · exact ⟨_,⟨_,rfl⟩,hk p⟩
      · exact ⟨_,⟨_,rfl⟩,hn p⟩
  refine ⟨e,ho,hb,he,?_,fun _ => Eventually.of_forall fun _ => ho _⟩
  intro y
  by_cases hy : y ∈ range E₁.incoming.map
  · obtain ⟨x,rfl⟩ := hy
    rw [hi]
    exact iff_of_true (E₂.incoming.incl x).property (E₁.incoming.incl x).property
  have hy' : e y ∉ range E₂.incoming.map := by
    rintro ⟨x,hx⟩
    exact hy ⟨x,e.injective ((hi x).trans hx)⟩
  have h := e.injective.mem_set_image (s := range E₁.outgoing.map) (a := y)
  rw [he,outgoing_iff,outgoing_iff,and_iff_left hy,and_iff_left hy'] at h
  exact h



/-- Transport a two-sided plot test from a parametrization whose range is
a neighborhood. No global inverse on the parameter space is needed. -/
lemma testFromPatch {X : Type v} {P : Plots X} {j : X → Y.X}
    {e : Y.X ≃ₜ Z.X} (p : X) (ho : range j ∈ 𝓝 (j p))
    (hj : matchesAt P (charts Y.smooth) j p) (hi : Function.Injective j)
    (he : matchesAt P (charts Z.smooth) (e ∘ j) p) :
    matchesAt (charts Y.smooth) (charts Z.smooth) e (j p) := by
  intro m s f x hx
  by_cases hc : ContinuousAt f x
  · let : Nonempty X := ⟨p⟩
    let g := Function.invFun j ∘ f
    have hg : g x = p := by
      unfold g
      rw [Function.comp_apply,hx,Function.leftInverse_invFun hi p]
    have hgf : j ∘ g =ᶠ[𝓝 x] f := by
      filter_upwards [hc.preimage_mem_nhds (show range j ∈ 𝓝 (f x) by rwa [hx])]
        with y hy using Function.invFun_eq hy
    have h := (hj m s g x hg).symm.trans (he m s g x hg)
    exact ⟨fun h₁ => CollarComparison.charts_congr
      (h.mp (CollarComparison.charts_congr h₁ hgf.symm)) (hgf.fun_comp e),
      fun h₂ => CollarComparison.charts_congr
        (h.mpr (CollarComparison.charts_congr h₂ (hgf.symm.fun_comp e))) hgf⟩
  · refine iff_of_false (fun h => hc h.1) (fun h => hc ?_)
    simpa only [← Function.comp_assoc,Homeomorph.symm_comp_self,Function.id_comp] using
      e.symm.continuous.continuousAt.comp h.1

lemma smoothFromTests {e : Y.X ≃ₜ Z.X}
    (h : Preserves (charts Y.smooth) (charts Z.smooth) e) :
    IsSmooth Y.smooth Z.smooth e := by
  intro y
  refine ⟨e.continuous.continuousAt,?_⟩
  intro c hc b hb hy hz
  have hp := CollarComparison.chart_symm_identity_plot (R := Y.smooth) hc (c.map_source hy)
  have hq := (h _ _ _ _ _ rfl).mp hp
  obtain ⟨U,ho,hu,G,hG,eg⟩ := hq.2 b hb (by rwa [Function.comp_apply,c.left_inv hy])
  refine ⟨U,ho,hu,G,hG,?_⟩
  filter_upwards [(c.continuousAt hy).eventually eg,c.open_source.mem_nhds hy] with z ez hz'
  change G (c z).val = (b (e (c.symm (c z)))).val at ez
  rwa [c.left_inv hz'] at ez

lemma finish (T₁ : Step D.outgoing E₁.outgoing N)
    (T₂ : Step D.outgoing E₂.outgoing N)
    (h₁ : T₁.glue.old ∘ D.incoming.map = E₁.incoming.map)
    (h₂ : T₂.glue.old ∘ D.incoming.map = E₂.incoming.map)
    (e : E₁.W.X ≃ₜ E₂.W.X)
    (h : Preserves (charts E₁.W.smooth) (charts E₂.W.smooth) e)
    (hi : ∀ x, e ∘ T₁.glue.old =ᶠ[𝓝 (D.incoming.map x)] T₂.glue.old) :
    IsDiffeomorphism E₁.W.smooth E₂.W.smooth e ∧
    e '' range E₁.outgoing.map = range E₂.outgoing.map ∧
    (∀ y, e y ∈ boundary E₂.W.smooth ↔ y ∈ boundary E₁.W.smooth) := by
  have hf := smoothFromTests h
  have hg := smoothFromTests h.inv
  have hb : ∀ y, e y ∈ boundary E₂.W.smooth ↔ y ∈ boundary E₁.W.smooth :=
    diffeomorph_boundary_iff E₁.W.smooth E₂.W.smooth ⟨e.toEquiv,hf,hg⟩
  refine ⟨⟨hf,e.symm,hg,e.symm_apply_apply,e.apply_symm_apply⟩,
    outgoing_image e hb ?_,hb⟩
  intro x
  rw [← h₁,← h₂]
  exact (hi x).eq_of_nhds



section Incoming
variable (T : Step D.outgoing E₁.outgoing N)

lemma incoming_off_foot (D : Cobordism A M) (N : Framing M k q) (x : A.X) :
    D.incoming.map x ∉ range (D.outgoing.map ∘ N.a) := by
  rintro ⟨p,hp⟩
  exact disjoint_left.mp D.separate ⟨x,rfl⟩ ⟨N.a p,Subtype.ext hp⟩

lemma incoming_off_block (x : A.X) :
    T.glue.old (D.incoming.map x) ∉ range T.glue.block := by
  rintro ⟨p,hp⟩
  obtain ⟨z,hz,_⟩ := (T.glue.meet _ _).mp hp.symm
  exact incoming_off_foot D N x ⟨z,hz⟩

lemma incoming_off_left (x : A.X) (z : Rim k q) (p : leftHalf T.glue.rounding.radius) :
    T.glue.rounding.left (z,p) ≠ D.incoming.map x := by
  intro he
  have hp : p.val.1 = 0 := (T.glue.rounding.leftFace (z,p)).mp (by
    rw [he]; exact (D.incoming.incl x).property)
  have hr := T.glue.rounding.pos.trans T.glue.rounding.small
  let u : Ioo (-T.glue.rounding.radius) T.glue.rounding.radius := ⟨0,neg_lt_zero.mpr hr,hr⟩
  let v : Ioo (-T.glue.rounding.radius) T.glue.rounding.radius := ⟨p.val.2,abs_lt.mp p.property.1.2⟩
  let l : Ioo (-T.glue.rounding.radius) T.glue.rounding.radius → leftHalf T.glue.rounding.radius := fun t =>
    ⟨(0,t.val),⟨by simpa using hr,abs_lt.mpr t.property⟩,le_rfl⟩
  let f : Ioo (-T.glue.rounding.radius) T.glue.rounding.radius → boundary D.W.smooth := fun t =>
    ⟨T.glue.rounding.left (z,l t),(T.glue.rounding.leftFace _).mpr rfl⟩
  have hc : Continuous f := by
    have hl : Continuous l := (continuous_const.prodMk continuous_subtype_val).subtype_mk _
    exact (T.glue.rounding.leftProduct.1.continuous.comp (continuous_const.prodMk hl)).subtype_mk _
  have hv : f v = D.incoming.incl x := by
    have hl : l v = p := Subtype.ext (Prod.ext hp.symm rfl)
    apply Subtype.ext
    change T.glue.rounding.left (z,l v) = _
    rw [hl]; exact he
  let : PreconnectedSpace (Ioo (-T.glue.rounding.radius) T.glue.rounding.radius) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  have hall : f ⁻¹' range D.incoming.incl = univ :=
    (D.incoming.components.preimage hc).eq_univ ⟨v,x,hv.symm⟩
  have hu : u ∈ f ⁻¹' range D.incoming.incl := by rw [hall]; trivial
  obtain ⟨y,hy⟩ := hu
  let b : quadrant T.glue.rounding.radius := ⟨(0,0),⟨by simpa using hr,by simpa using hr⟩,le_rfl,le_rfl⟩
  apply incoming_off_block T y
  refine ⟨T.glue.rounding.right (z,b),?_⟩
  have ey : D.incoming.map y = T.glue.rounding.left (z,l u) := congrArg Subtype.val hy
  rw [ey,T.glue.rounding.oldChart,T.glue.rounding.blockChart]

lemma incoming_off_chart (x : A.X) :
    T.glue.old (D.incoming.map x) ∉ range T.glue.rounding.chart := by
  rintro ⟨⟨z,p⟩,hp⟩
  obtain ⟨b,rfl⟩ := T.glue.rounding.change.surjective p
  rcases le_total 0 b.val.1 with h|h
  · let l : leftHalf T.glue.rounding.radius := ⟨b.val,b.property.1,h⟩
    apply incoming_off_left T x z l
    exact T.glue.oldEmb.injective ((T.glue.rounding.oldChart (z,l)).trans hp)
  · by_cases hh : 0 ≤ b.val.1
    · let l : leftHalf T.glue.rounding.radius := ⟨b.val,b.property.1,hh⟩
      exact incoming_off_left T x z l (T.glue.oldEmb.injective ((T.glue.rounding.oldChart (z,l)).trans hp))
    let r : quadrant T.glue.rounding.radius := ⟨b.val,b.property.1,h,b.property.2.resolve_left hh⟩
    exact incoming_off_block T x ⟨_,(T.glue.rounding.blockChart (z,r)).trans hp⟩

lemma incoming_test (x : A.X) :
    matchesAt (charts D.W.smooth) (charts E₁.W.smooth) T.glue.old (D.incoming.map x) := by
  apply T.glue.original _ _ (incoming_off_foot D N x)
  rintro ⟨p,_,hp⟩
  exact incoming_off_chart T x ⟨p,hp⟩

end Incoming


lemma old_neighborhood (P : Pushout W Y a) (x : W.X) (hx : x ∉ range a) :
    range P.old ∈ 𝓝 (P.old x) := by
  let : CompactSpace (Disk k) := Surgery.Radial.ballCompact
  let : CompactSpace (Disk q) := Surgery.Radial.ballCompact
  let : T2Space Y.X := Y.smooth.topologicalManifold.hausdorff
  have ho := (isCompact_range P.blockEmb.continuous).isClosed.isOpen_compl
  have hn : P.old x ∉ range P.block := by
    rintro ⟨p,hp⟩
    obtain ⟨z,hz,_⟩ := (P.meet _ _).mp hp.symm
    exact hx ⟨z,hz⟩
  filter_upwards [ho.mem_nhds hn] with y hy
  obtain ⟨u|u,rfl⟩ := P.quotientMap.surjective y
  · exact ⟨_,rfl⟩
  · exact (hy ⟨_,rfl⟩).elim

lemma block_neighborhood (P : Pushout W Y a) (hw : CompactSpace W.X)
    (p : Handle k q) (hp : p ∉ range wall) :
    range P.block ∈ 𝓝 (P.block p) := by
  let : T2Space Y.X := Y.smooth.topologicalManifold.hausdorff
  have ho := (isCompact_range P.oldEmb.continuous).isClosed.isOpen_compl
  have hn : P.block p ∉ range P.old := by
    rintro ⟨x,hx⟩
    obtain ⟨z,_,hz⟩ := (P.meet _ _).mp hx
    exact hp ⟨z,hz⟩
  filter_upwards [ho.mem_nhds hn] with y hy
  obtain ⟨u|u,rfl⟩ := P.quotientMap.surjective y
  · exact (hy ⟨_,rfl⟩).elim
  · exact ⟨_,rfl⟩


/-- Replace a homeomorphism inside an open chart. The new chart has
the same image, and agreement is only required off a closed inner set. -/
lemma replaceChart {X : Type*} {B : Type*} {C : Type*}
    [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace C]
    [CompactSpace B] [T2Space C] (e : B ≃ₜ C)
    {j : X → B} {l : X → C} (hj : IsOpenEmbedding j) (hl : IsOpenEmbedding l)
    (hr : range (e ∘ j) = range l)
    {K : Set B} (hk : IsClosed K) (hs : K ⊆ range j)
    (he : ∀ x, j x ∉ K → l x = e (j x)) :
    ∃ F : B ≃ₜ C, F ∘ j = l ∧ ∀ y ∉ K, F y = e y := by
  let f := Function.extend j l e
  have h : f ∘ j = l := funext (hj.injective.extend_apply l e)
  have ho (y) (hy : y ∉ range j) : f y = e y := Function.extend_apply' _ _ _ hy
  have hout (y) (hy : y ∉ K) : f y = e y := by
    by_cases hm : y ∈ range j
    · obtain ⟨x,rfl⟩ := hm
      exact (congrFun h x).trans (he x hy)
    exact ho y hm
  have hc : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro y
    by_cases hm : y ∈ range j
    · obtain ⟨x,rfl⟩ := hm
      have hh : Tendsto (f ∘ j) (𝓝 x) (𝓝 (f (j x))) := by
        change ContinuousAt (f ∘ j) x
        rw [h]; exact hl.continuous.continuousAt
      rwa [← tendsto_map'_iff,hj.map_nhds_eq] at hh
    exact e.continuous.continuousAt.congr
      (eventuallyEq_of_mem (hk.isOpen_compl.mem_nhds (mt (@hs y) hm)) fun z hz =>
        (hout z hz).symm)
  have hmem (y) : f y ∈ range l ↔ y ∈ range j := by
    by_cases hm : y ∈ range j
    · obtain ⟨x,rfl⟩ := hm
      exact iff_of_true ⟨x,(congrFun h x).symm⟩ ⟨x,rfl⟩
    rw [ho y hm,← hr,range_comp,e.injective.mem_set_image]
  have hi : Function.Injective f := by
    intro y z heq
    have hyz := (hmem y).symm.trans ((iff_of_eq (congrArg (· ∈ range l) heq)).trans (hmem z))
    by_cases hm : y ∈ range j
    · obtain ⟨b,rfl⟩ := hyz.mp hm
      obtain ⟨a,rfl⟩ := hm
      exact congrArg j (hl.injective (((congrFun h a).symm.trans heq).trans (congrFun h b)))
    exact e.injective (((ho y hm).symm.trans heq).trans (ho z (mt hyz.mpr hm)))
  have sur : Function.Surjective f := by
    intro z
    obtain ⟨y,rfl⟩ := e.surjective z
    by_cases hm : y ∈ range j
    · obtain ⟨x,rfl⟩ := hm
      obtain ⟨a,ha⟩ := show e (j x) ∈ range l by rw [← hr]; exact ⟨x,rfl⟩
      exact ⟨_,(congrFun h a).trans ha⟩
    exact ⟨y,ho y hm⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hi,sur⟩) hc,h,hout⟩


lemma tests_congr {e f : Y.X ≃ₜ Z.X} {y : Y.X}
    (h : matchesAt (charts Y.smooth) (charts Z.smooth) e y)
    (he : ⇑e =ᶠ[𝓝 y] ⇑f) :
    matchesAt (charts Y.smooth) (charts Z.smooth) f y := by
  intro m s g x hx
  have hh := h m s g x hx
  have eq (hg : ContinuousAt g x) : e ∘ g =ᶠ[𝓝 x] f ∘ g :=
    he.comp_tendsto (by rw [← hx]; exact hg)
  constructor
  · exact fun hp => CollarComparison.charts_congr (hh.mp hp) (eq hp.1)
  intro hp
  have hg : ContinuousAt g x := by
    simpa only [← Function.comp_assoc,Homeomorph.symm_comp_self,Function.id_comp] using
      f.symm.continuous.continuousAt.comp hp.1
  exact hh.mpr (CollarComparison.charts_congr hp (eq hg).symm)

/-- A signed parametrization which works in both smooth structures. -/
def CommonBand (e : Y.X ≃ₜ Z.X) (y : Y.X) (k q : ℕ) : Prop :=
  ∃ (U : Set (Wall k q)) (r : ℝ) (j : Band U r → Y.X),
    y ∈ range j ∧ openProduct (bandPlots U r) (charts Y.smooth) j ∧
    openProduct (bandPlots U r) (charts Z.smooth) (e ∘ j)

lemma CommonBand.test {e : Y.X ≃ₜ Z.X} {y : Y.X} (h : CommonBand e y k q) :
    matchesAt (charts Y.smooth) (charts Z.smooth) e y := by
  obtain ⟨U,r,j,⟨p,rfl⟩,hj,hl⟩ := h
  exact testFromPatch p (hj.1.isOpen_range.mem_nhds ⟨p,rfl⟩)
    (hj.2 p) hj.1.injective (hl.2 p)

lemma awayFromRounding (P : Attachment W Y a) (Q : Attachment W Z a)
    (hw : CompactSpace W.X)
    (F : W.X ≃ₜ W.X) (G : Handle k q ≃ₜ Handle k q)
    (hf : Preserves (charts W.smooth) (charts W.smooth) F)
    (hg : Preserves (handlePlots k q) (handlePlots k q) G)
    (e : Y.X ≃ₜ Z.X)
    (ho : ∀ x, e (P.old x) = Q.old (F x)) (hb : ∀ p, e (P.block p) = Q.block (G p))
    (y : Y.X) (hy : y ∉ P.rounding.zone) (hz : e y ∉ Q.rounding.zone)
    (hs : y ∈ range P.old → y ∈ range P.block → CommonBand e y k q) :
    matchesAt (charts Y.smooth) (charts Z.smooth) e y := by
  have orng : range (e ∘ P.old) = range Q.old := by
    rw [show e ∘ P.old = Q.old ∘ F from funext ho,range_comp,F.surjective.range_eq,image_univ]
  have brng : range (e ∘ P.block) = range Q.block := by
    rw [show e ∘ P.block = Q.block ∘ G from funext hb,range_comp,G.surjective.range_eq,image_univ]
  by_cases h₁ : y ∈ range P.old
  · by_cases h₂ : y ∈ range P.block
    · exact (hs h₁ h₂).test
    obtain ⟨x,rfl⟩ := h₁
    have hx : x ∉ range a := by
      rintro ⟨z,rfl⟩
      exact h₂ ⟨_,((P.meet _ (wall z)).mpr ⟨z,rfl,rfl⟩).symm⟩
    have fx : F x ∉ range a := by
      rintro ⟨z,hz'⟩
      have hm : e (P.old x) ∈ range Q.block :=
        ⟨wall z,((ho x).trans ((Q.meet _ _).mpr ⟨z,hz',rfl⟩)).symm⟩
      rw [← brng,range_comp,e.injective.mem_set_image] at hm
      exact h₂ hm
    apply testFromPatch x (old_neighborhood _ x hx) (P.original x hy hx) P.oldEmb.injective
    rw [show e ∘ P.old = Q.old ∘ F from funext ho]
    rw [ho] at hz
    intro m s g b hgb
    exact (hf x m s g b hgb).trans (Q.original _ hz fx m s (F ∘ g) b (congrArg F hgb))
  obtain ⟨x|p,rfl⟩ := P.quotientMap.surjective y
  · exact (h₁ ⟨x,rfl⟩).elim
  change e (P.block p) ∉ _ at hz
  have hp : p ∉ range wall := by
    rintro ⟨z,rfl⟩
    exact h₁ ⟨_,(P.meet (a z) _).mpr ⟨z,rfl,rfl⟩⟩
  have gp : G p ∉ range wall := by
    rintro ⟨z,hz'⟩
    have hm : e (P.block p) ∈ range Q.old :=
      ⟨a z,((Q.meet _ _).mpr ⟨z,rfl,hz'⟩).trans (hb p).symm⟩
    rw [← orng,range_comp,e.injective.mem_set_image] at hm
    exact h₁ hm
  apply testFromPatch p (block_neighborhood _ hw p hp) (P.added p hy hp) P.blockEmb.injective
  rw [show e ∘ P.block = Q.block ∘ G from funext hb]
  rw [hb] at hz
  intro m s g b hgb
  exact (hg p m s g b hgb).trans (Q.added _ hz gp m s (G ∘ g) b (congrArg G hgb))


/-- Global relative comparison given a compatible transition on an open
neighborhood of both rounding zones and common signed bands on the remaining
wall. No differentiability of the quotient comparison in the zones is used. -/
theorem compareByPatches (T₁ : Step D.outgoing E₁.outgoing N)
    (T₂ : Step D.outgoing E₂.outgoing N)
    (h₁ : T₁.glue.old ∘ D.incoming.map = E₁.incoming.map)
    (h₂ : T₂.glue.old ∘ D.incoming.map = E₂.incoming.map)
    (F : D.W.X ≃ₜ D.W.X) (G : Handle k q ≃ₜ Handle k q)
    (hf : Preserves (charts D.W.smooth) (charts D.W.smooth) F)
    (hg : Preserves (handlePlots k q) (handlePlots k q) G)
    (hi : ∀ x, ⇑F =ᶠ[𝓝 (D.incoming.map x)] id)
    (e : E₁.W.X ≃ₜ E₂.W.X)
    (ho : ∀ x, e (T₁.glue.old x) = T₂.glue.old (F x))
    (hb : ∀ p, e (T₁.glue.block p) = T₂.glue.block (G p))
    {X : Type v} [TopologicalSpace X] {P : Plots X}
    {j : X → E₁.W.X} {l : X → E₂.W.X}
    (hj : openProduct P (charts E₁.W.smooth) j)
    (hl : openProduct P (charts E₂.W.smooth) l)
    (hr : range (e ∘ j) = range l)
    (hz₁ : T₁.glue.rounding.zone ⊆ range j)
    (hz₂ : T₂.glue.rounding.zone ⊆ range l)
    {K : Set E₁.W.X} (hk : IsClosed K) (hs : K ⊆ range j)
    (ha : ∀ x, T₁.glue.old (D.incoming.map x) ∉ K)
    (he : ∀ x, j x ∉ K → l x = e (j x))
    (hw : ∀ y ∉ range j, y ∈ range T₁.glue.old → y ∈ range T₁.glue.block →
      CommonBand e y k q) :
    ∃ H : E₁.W.X → E₂.W.X,
      IsDiffeomorphism E₁.W.smooth E₂.W.smooth H ∧
      H '' range E₁.outgoing.map = range E₂.outgoing.map ∧
      (∀ y, H y ∈ boundary E₂.W.smooth ↔ y ∈ boundary E₁.W.smooth) ∧
      ∀ x, H ∘ T₁.glue.old =ᶠ[𝓝 (D.incoming.map x)] T₂.glue.old := by
  let : CompactSpace E₁.W.X := E₁.compact
  let : T2Space E₂.W.X := E₂.W.smooth.topologicalManifold.hausdorff
  obtain ⟨H,hjH,hout⟩ := replaceChart e hj.1 hl.1 hr hk hs he
  have hin (x) : H ∘ T₁.glue.old =ᶠ[𝓝 (D.incoming.map x)] T₂.glue.old := by
    filter_upwards [hi x,T₁.glue.oldEmb.continuous.continuousAt.preimage_mem_nhds
      (hk.isOpen_compl.mem_nhds (ha x))] with y hy hy'
    exact ((hout _ hy').trans (ho y)).trans (congrArg T₂.glue.old hy)
  have hm : Preserves (charts E₁.W.smooth) (charts E₂.W.smooth) H := by
    intro y
    by_cases hy : y ∈ range j
    · obtain ⟨x,rfl⟩ := hy
      apply testFromPatch x (hj.1.isOpen_range.mem_nhds ⟨x,rfl⟩) (hj.2 x) hj.1.injective
      rw [hjH]; exact hl.2 x
    have hz : e y ∉ T₂.glue.rounding.zone := by
      intro h
      have h' := hz₂ h
      rw [← hr,range_comp,e.injective.mem_set_image] at h'
      exact hy h'
    apply tests_congr (awayFromRounding T₁.glue T₂.glue D.compact F G hf hg e ho hb y
      (mt (@hz₁ y) hy) hz (hw y hy))
    filter_upwards [hk.isOpen_compl.mem_nhds (mt (@hs y) hy)] with z hz' using (hout z hz').symm
  obtain ⟨hd,hr',hb'⟩ := finish T₁ T₂ h₁ h₂ H hm hin
  exact ⟨H,hd,hr',hb',hin⟩


section Rim
variable {P : Pushout W Y a} (R : Rounding P)

def sharp (p : Rim k q × angle R.radius) := R.chart (p.1,R.change p.2)

def inner (s : ℝ) : Set Y.X :=
  sharp R '' {p | |p.2.val.1| ≤ s ∧ |p.2.val.2| ≤ s}

lemma inner_subset (s) : inner R s ⊆ range R.chart := by
  rintro _ ⟨p,_,rfl⟩
  exact ⟨_,rfl⟩

lemma compactAngle {s} (h : s < R.radius) :
    IsCompact {p : angle R.radius | |p.val.1| ≤ s ∧ |p.val.2| ≤ s} := by
  let I := Icc (-s) s
  let B := {p : angle R.radius | |p.val.1| ≤ s ∧ |p.val.2| ≤ s}
  have hc : IsCompact B := by
    apply IsEmbedding.subtypeVal.isCompact_iff.mpr
    have he : Subtype.val '' B =
        (I ×ˢ I) ∩ ({p : Plane | 0 ≤ p.1} ∪ {p : Plane | 0 ≤ p.2}) := by
      ext p
      constructor
      · rintro ⟨t,ht,rfl⟩
        exact ⟨⟨abs_le.mp ht.1,abs_le.mp ht.2⟩,t.property.2⟩
      · rintro ⟨⟨hu,hv⟩,hh⟩
        have h₁ := abs_le.mpr hu
        have h₂ := abs_le.mpr hv
        exact ⟨⟨p,⟨h₁.trans_lt h,h₂.trans_lt h⟩,hh⟩,⟨h₁,h₂⟩,rfl⟩
    rw [he]
    exact (isCompact_Icc.prod isCompact_Icc).inter_right
      ((isClosed_le continuous_const continuous_fst).union (isClosed_le continuous_const continuous_snd))
  exact hc

lemma inner_closed {s} (h : s < R.radius) : IsClosed (inner R s) := by
  let : T2Space Y.X := Y.smooth.topologicalManifold.hausdorff
  let : CompactSpace (HandleData.Sphere k) := Surgery.Radial.sphereCompact
  let : CompactSpace (HandleData.Sphere q) := Surgery.Radial.sphereCompact
  let B := {p : angle R.radius | |p.val.1| ≤ s ∧ |p.val.2| ≤ s}
  have hc : IsCompact B := compactAngle R h
  have cs : Continuous (sharp R) :=
    R.product.1.continuous.comp (continuous_fst.prodMk (R.change.continuous.comp continuous_snd))
  have eq : inner R s = sharp R '' (univ ×ˢ B) := by
    unfold inner
    congr 1
    ext p
    exact ⟨fun h => ⟨mem_univ _,h⟩,fun h => h.2⟩
  rw [eq]
  exact ((isCompact_univ.prod hc).image cs).isClosed

lemma sharp_range : range (sharp R) = range R.chart := by
  ext y
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨_,rfl⟩
  · rintro ⟨⟨z,b⟩,rfl⟩
    obtain ⟨p,rfl⟩ := R.change.surjective b
    exact ⟨(z,p),rfl⟩

end Rim

section Comparison
variable (T₁ : Step D.outgoing E₁.outgoing N) (T₂ : Step D.outgoing E₂.outgoing N)
  (e : E₁.W.X ≃ₜ E₂.W.X)

abbrev Corner (T : Step D.outgoing E₁.outgoing N) :=
  Rim k q × angle T.glue.rounding.radius
abbrev Rounded (T : Step D.outgoing E₁.outgoing N) :=
  Rim k q × T.glue.rounding.domain

def roundMap (T : Step D.outgoing E₁.outgoing N) : Corner T ≃ₜ Rounded T :=
  (Homeomorph.refl _).prodCongr T.glue.rounding.change

theorem compareWithTransition
    (h₁ : T₁.glue.old ∘ D.incoming.map = E₁.incoming.map)
    (h₂ : T₂.glue.old ∘ D.incoming.map = E₂.incoming.map)
    (F : D.W.X ≃ₜ D.W.X) (G : Handle k q ≃ₜ Handle k q)
    (hf : Preserves (charts D.W.smooth) (charts D.W.smooth) F)
    (hg : Preserves (handlePlots k q) (handlePlots k q) G)
    (hi : ∀ x, ⇑F =ᶠ[𝓝 (D.incoming.map x)] id)
    (ho : ∀ x, e (T₁.glue.old x) = T₂.glue.old (F x))
    (hb : ∀ p, e (T₁.glue.block p) = T₂.glue.block (G p))
    (hw : ∀ y ∉ range T₁.glue.rounding.chart, y ∈ range T₁.glue.old →
      y ∈ range T₁.glue.block → CommonBand e y k q)
    (t : Corner T₁ ≃ₜ Corner T₂) (b : Rounded T₁ ≃ₜ Rounded T₂)
    (ht : ∀ p, e (sharp T₁.glue.rounding p) = sharp T₂.glue.rounding (t p))
    (hs : Preserves (seamPlots k q T₁.glue.rounding.domain)
      (seamPlots k q T₂.glue.rounding.domain) b)
    (s : ℝ) (hr : s < T₁.glue.rounding.radius)
    (he : ∀ p : Corner T₁, p.2.val ∉ square s →
      b (roundMap T₁ p) = roundMap T₂ (t p)) :
    ∃ H : E₁.W.X → E₂.W.X,
      IsDiffeomorphism E₁.W.smooth E₂.W.smooth H ∧
      H '' range E₁.outgoing.map = range E₂.outgoing.map ∧
      (∀ y, H y ∈ boundary E₂.W.smooth ↔ y ∈ boundary E₁.W.smooth) ∧
      ∀ x, H ∘ T₁.glue.old =ᶠ[𝓝 (D.incoming.map x)] T₂.glue.old := by
  have hl := product_comp T₂.glue.rounding.product ⟨b.isOpenEmbedding,hs⟩
  have hrange : range (T₂.glue.rounding.chart ∘ b) = range T₂.glue.rounding.chart := by
    rw [range_comp,b.surjective.range_eq,image_univ]
  refine compareByPatches T₁ T₂ h₁ h₂ F G hf hg hi e ho hb T₁.glue.rounding.product
    hl ?_ ?_ ?_ (inner_closed _ hr) (inner_subset _ _) ?_ ?_ hw
  · rw [hrange,range_comp,← sharp_range,← sharp_range T₂.glue.rounding,
      ← range_comp,show e ∘ sharp T₁.glue.rounding = sharp T₂.glue.rounding ∘ t from funext ht,
      range_comp,t.surjective.range_eq,image_univ]
  · exact image_subset_range _ _
  · rw [hrange]; exact image_subset_range _ _
  · exact fun x h => incoming_off_chart T₁ x (inner_subset _ _ h)
  · intro x hx
    obtain ⟨p,rfl⟩ := (roundMap T₁).surjective x
    have hnot : p.2.val ∉ square s := fun h => hx ⟨p,⟨h.1.le,h.2.le⟩,rfl⟩
    rw [Function.comp_apply,he p hnot]
    exact (ht p).symm


/-- When the two domains agree in the plane, the identity in ambient
coordinates works even if the pullback homeomorphisms are unrelated. -/
lemma unchangedDomain (t : Corner T₁ ≃ₜ Corner T₂) (b : Rounded T₁ ≃ₜ Rounded T₂)
    (ht : ∀ p, (t p).1 = p.1 ∧ (t p).2.val = p.2.val)
    (hb : ∀ p, (b p).1 = p.1 ∧ (b p).2.val = p.2.val)
    (hr : T₁.glue.rounding.radius = T₂.glue.rounding.radius) :
    Preserves (seamPlots k q T₁.glue.rounding.domain)
      (seamPlots k q T₂.glue.rounding.domain) b ∧
    ∃ s < T₁.glue.rounding.radius, ∀ p : Corner T₁, p.2.val ∉ square s →
      b (roundMap T₁ p) = roundMap T₂ (t p) := by
  constructor
  · intro p n s f x _
    unfold seamPlots ambient
    simp only [Function.comp_def,(hb _).1,(hb _).2]
  · refine ⟨max T₁.glue.rounding.support T₂.glue.rounding.support,
      max_lt T₁.glue.rounding.small (hr.symm ▸ T₂.glue.rounding.small),?_⟩
    intro p hp
    have h₁ : p.2.val ∉ square T₁.glue.rounding.support :=
      fun h => hp ⟨h.1.trans_le (le_max_left _ _),h.2.trans_le (le_max_left _ _)⟩
    have h₂ : (t p).2.val ∉ square T₂.glue.rounding.support := by
      rw [(ht p).2]
      exact fun h => hp ⟨h.1.trans_le (le_max_right _ _),h.2.trans_le (le_max_right _ _)⟩
    refine Prod.ext ((hb _).1.trans (ht p).1.symm) (Subtype.ext ?_)
    exact (hb _).2.trans ((T₁.glue.rounding.fixed _ h₁).trans
      ((ht p).2.symm.trans (T₂.glue.rounding.fixed _ h₂).symm))

end Comparison
end JointTopology.Cancellation.StepCompare

namespace JointTopology.Cancellation.StepCompare.Graph
open HandleData Set Topology Filter
open scoped ContDiff
universe u
open private JointTopology.RoundCompare.rootSmooth from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SRoundCompare



/-- Move both normal coordinates by the same scalar. The inverse is found
by solving a single strictly increasing equation along the diagonal. -/
def move (v : Plane → ℝ) (t : ℝ) (p : Plane) : Plane :=
  (p.1 + t * v p, p.2 + t * v p)

theorem smallMove {v : Plane → ℝ} (hv : ContDiff ℝ ∞ v) (hk : HasCompactSupport v) :
    ∀ᶠ t : ℝ in 𝓝 0, ∃ e : Plane ≃ₜ Plane, ⇑e = move v t ∧
      ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm := by
  obtain ⟨M,hM⟩ := (hk.fderiv_apply ℝ (1,1)).exists_bound_of_continuous
    ((hv.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hn : ∀ᶠ t : ℝ in 𝓝 0, |t| * M < 1 :=
    (show ContinuousAt (fun t : ℝ => |t| * M) 0 by fun_prop).eventually_lt
      continuousAt_const (by simp)
  filter_upwards [hn] with t ht
  let L : Plane × ℝ → ℝ := fun z => z.2 + t * v (z.1.1 + z.2,z.1.2 + z.2)
  have hL : ContDiff ℝ ∞ L := by unfold L; fun_prop
  have hd (p : Plane) (y : ℝ) : 0 < deriv (fun a => L (p,a)) y := by
    have hu : HasDerivAt (fun a => (p.1+a,p.2+a)) (1,1) y :=
      ((hasDerivAt_id' y).const_add p.1).prodMk ((hasDerivAt_id' y).const_add p.2)
    have hx := ((hv.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt y hu)
    have he := ((hasDerivAt_id' y).add (hx.const_mul t)).deriv
    rw [show deriv (fun a => L (p,a)) y = _ from he]
    have h := hM (p.1+y,p.2+y)
    rw [Real.norm_eq_abs] at h
    have hh := (mul_le_mul_of_nonneg_left h (abs_nonneg t)).trans_lt ht
    rw [← abs_mul] at hh
    exact by linarith [(abs_lt.mp hh).1]
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuous hv.continuous
  let r := |t| * B
  have hbound (p : Plane) : |t * v p| ≤ r := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (by simpa using hB p) (abs_nonneg t)
  have ex (p : Plane) : ∃ y, L (p,y) = 0 := by
    have hr : 0 ≤ r := (abs_nonneg _).trans (hbound p)
    have hl : L (p,-r) ≤ 0 := by
      unfold L
      linarith only [(abs_le.mp (hbound (p.1 + -r,p.2 + -r))).2]
    have hu : 0 ≤ L (p,r) := by
      unfold L
      linarith only [(abs_le.mp (hbound (p.1 + r,p.2 + r))).1]
    obtain ⟨a,_,ha⟩ := intermediate_value_Icc (neg_le_self hr)
      (f := fun y => L (p,y)) (hL.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
      (show (0 : ℝ) ∈ Icc _ _ from ⟨hl,hu⟩)
    exact ⟨a,ha⟩
  choose g hg using ex
  have uniq (p : Plane) (y : ℝ) (hy : L (p,y) = 0) : g p = y :=
    (strictMono_of_deriv_pos (hd p)).injective ((hg p).trans hy.symm)
  have gs : ContDiff ℝ ∞ g := contDiff_iff_contDiffAt.mpr fun p =>
    JointTopology.RoundCompare.rootSmooth (L := L) isOpen_univ (mem_univ _) (hg p)
      hL.contDiffAt (hd p _) (Eventually.of_forall fun z y _ => uniq z y)
  let f : Plane → Plane := fun p => (p.1 + g p,p.2 + g p)
  have sf : ContDiff ℝ ∞ f := by unfold f; fun_prop
  have sm : ContDiff ℝ ∞ (move v t) := by unfold move; fun_prop
  have left : Function.LeftInverse f (move v t) := by
    intro p
    have eg : g (move v t p) = -(t * v p) := by
      apply uniq
      simp [move,L]
    unfold f
    rw [eg]
    simp [move]
  have right : Function.RightInverse f (move v t) := by
    intro p
    have hz : g p + t * v (f p) = 0 := hg p
    exact Prod.ext (show p.1 + g p + t * v (f p) = p.1 by linarith)
      (show p.2 + g p + t * v (f p) = p.2 by linarith)
  exact ⟨⟨⟨_,_,left,right⟩,sm.continuous,sf.continuous⟩,rfl,sm,sf⟩


def Related (s : ℝ) (U V : Set Plane) : Prop :=
  ∃ e : Plane ≃ₜ Plane, ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm ∧
    (∀ p, p ∉ square s → e p = p) ∧ ∀ p, p ∈ U ↔ e p ∈ V

variable {s r a : ℝ} {U V W : Set Plane}

lemma Related.trans (h : Related s U V) (j : Related s V W) : Related s U W := by
  obtain ⟨e,he,hi,ho,hm⟩ := h
  obtain ⟨b,hb,hj,hp,hn⟩ := j
  refine ⟨e.trans b,hb.comp he,hi.comp hj,?_,fun p => (hm p).trans (hn _)⟩
  intro p h
  exact (congrArg b (ho p h)).trans (hp p h)

lemma Related.symm (h : Related s U V) : Related s V U := by
  obtain ⟨e,he,hi,ho,hm⟩ := h
  refine ⟨e.symm,hi,he,fun p h => e.symm_apply_eq.mpr (ho p h).symm,fun p => ?_⟩
  simpa only [Homeomorph.apply_symm_apply] using (hm (e.symm p)).symm

lemma propagate (D : unitInterval → Set Plane)
    (step : ∀ a, ∀ᶠ t in 𝓝 a, Related s (D a) (D t)) : Related s (D 0) (D 1) := by
  let A : Set unitInterval := {t | Related s (D 0) (D t)}
  have h : IsClopen A := by
    constructor
    · apply isOpen_compl_iff.mp
      refine isOpen_iff_mem_nhds.mpr fun a ha => ?_
      exact (step a).mono fun t ht h' => ha (Related.trans h' ht.symm)
    · exact isOpen_iff_mem_nhds.mpr fun a ha => (step a).mono fun t ht => Related.trans ha ht
  have h₀ : (0 : unitInterval) ∈ A := (step 0).self_of_nhds
  exact show (1 : unitInterval) ∈ A by rw [h.eq_univ ⟨_,h₀⟩]; trivial

def domain (r : ℝ) (f : ℝ → ℝ) : Set Plane :=
  {p | p ∈ square r ∧ f (p.1-p.2) ≤ p.1+p.2}

def mix (t : ℝ) (f g : ℝ → ℝ) (w : ℝ) := (1-t)*f w+t*g w

lemma mix_iff {f g : ℝ → ℝ} {w y t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (h : f w ≤ y ↔ g w ≤ y) : mix t f g w ≤ y ↔ f w ≤ y := by
  unfold mix
  rcases ht with ⟨h₁,h₂⟩
  by_cases hf : f w ≤ y
  · exact iff_of_true (by nlinarith [mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr h₂),
      mul_le_mul_of_nonneg_left (h.mp hf) h₁]) hf
  have hg := lt_of_not_ge (mt h.mpr hf)
  refine iff_of_false ?_ hf
  apply not_le.mpr
  rcases h₁.eq_or_lt with eq|lt
  · rw [← eq]; simpa using lt_of_not_ge hf
  linarith [mul_lt_mul_of_pos_left hg lt,
    mul_le_mul_of_nonneg_left (lt_of_not_ge hf).le (sub_nonneg.mpr h₂)]

def velocity (f g : ℝ → ℝ) (χ : Plane → ℝ) (p : Plane) :=
  χ p * (g (p.1-p.2) - f (p.1-p.2)) / 2

lemma transport {f g : ℝ → ℝ} {χ : Plane → ℝ}
    (hc : ∀ p, χ p ∈ Icc (0:ℝ) 1)
    (ha : ∀ p ∈ square r, χ p ≠ 1 →
      (p ∈ domain r f ↔ p ∈ domain r g))
    (x y : unitInterval) (e : Plane ≃ₜ Plane)
    (he : ⇑e = move (velocity f g χ) (y.val-x.val))
    (hoff : ∀ p, p ∉ square r → e p = p) (p : Plane) :
    p ∈ domain r (mix x.val f g) ↔ e p ∈ domain r (mix y.val f g) := by
  by_cases hp : p ∈ square r
  swap
  · rw [hoff p hp]
    exact iff_of_false (fun h => hp h.1) (fun h => hp h.1)
  have hq : e p ∈ square r := by
    by_contra h
    exact h ((e.injective (hoff _ h)).symm ▸ hp)
  let t := (1-χ p)*y.val+χ p*x.val
  have ht : t ∈ Icc (0:ℝ) 1 := by
    obtain ⟨hl,hu⟩ := hc p
    exact ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr hu) y.property.1) (mul_nonneg hl x.property.1),
      by unfold t; linarith [mul_le_mul_of_nonneg_left y.property.2 (sub_nonneg.mpr hu),
        mul_le_mul_of_nonneg_left x.property.2 hl]⟩
  have hm : mix x.val f g (p.1-p.2) ≤ p.1+p.2 ↔ mix t f g (p.1-p.2) ≤ p.1+p.2 := by
    by_cases h : χ p = 1
    · simp [t,h]
    have hfg := ha p hp h
    simp only [domain,mem_ofPred_eq,hp,true_and] at hfg
    exact (mix_iff x.property hfg).trans (mix_iff ht hfg).symm
  simp only [domain,mem_ofPred_eq,hp,hq,true_and,hm]
  rw [he]
  have hdiff : (move (velocity f g χ) (y.val-x.val) p).1 -
      (move (velocity f g χ) (y.val-x.val) p).2 = p.1-p.2 := by unfold move; ring
  rw [hdiff]
  unfold move mix velocity t
  constructor <;> intro h <;> linarith


lemma square_mono (h : a ≤ s) : square a ⊆ square s :=
  fun _ p => ⟨p.1.trans_le h,p.2.trans_le h⟩

/-- The interpolation applies to arbitrary smooth graphs with the same
epigraph outside a smaller square. There are no bounds on slopes. -/
theorem compareGraphs {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (ha : 0 < a) (has : a < s) (hs : s < r)
    (agree : ∀ p ∉ square a, p ∈ domain r f ↔ p ∈ domain r g) :
    Related s (domain r f) (domain r g) := by
  let η : ContDiffBump (0:ℝ) := ⟨a,s,ha,has⟩
  let χ : Plane → ℝ := fun p => η p.1 * η p.2
  have hc (p) : χ p ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg η.nonneg η.nonneg,(mul_le_of_le_one_right η.nonneg η.le_one).trans η.le_one⟩
  have hχ : ContDiff ℝ ∞ χ := (η.contDiff.comp contDiff_fst).mul (η.contDiff.comp contDiff_snd)
  have hv : ContDiff ℝ ∞ (velocity f g χ) := by unfold velocity; fun_prop
  have off (p) (h : p ∉ square s) : velocity f g χ p = 0 := by
    have hz (u : ℝ) (hu : ¬ |u| < s) : η u = 0 := η.zero_of_le_dist (by
      simpa [η,Real.dist_eq] using le_of_not_gt hu)
    by_cases hp : |p.1| < s
    · simp [velocity,χ,hz p.2 (fun h₂ => h ⟨hp,h₂⟩)]
    · simp [velocity,χ,hz p.1 hp]
  have hk : HasCompactSupport (velocity f g χ) := by
    apply HasCompactSupport.intro (K := Icc (-s) s ×ˢ Icc (-s) s) (isCompact_Icc.prod isCompact_Icc)
    exact fun p h => off p (fun hp => h ⟨abs_le.mp hp.1.le,abs_le.mp hp.2.le⟩)
  let D := fun t : unitInterval => domain r (mix t.val f g)
  have eq₀ : D 0 = domain r f := by ext p; simp [D,domain,mix]
  have eq₁ : D 1 = domain r g := by ext p; simp [D,domain,mix]
  rw [← eq₀,← eq₁]
  apply propagate
  intro x
  have ht : Tendsto (fun y : unitInterval => y.val - x.val) (𝓝 x) (𝓝 0) := by
    simpa using (continuous_subtype_val.continuousAt (x := x)).tendsto.sub_const x.val
  filter_upwards [ht.eventually (smallMove hv hk)] with y hy
  obtain ⟨e,he,hf',hg'⟩ := hy
  have fixed (p) (h : p ∉ square s) : e p = p := by rw [he]; simp [move,off p h]
  refine ⟨e,hf',hg',fixed,transport hc ?_ x y e he (fun p h =>
    fixed p (mt (@square_mono _ _ hs.le p) h))⟩
  intro p _ h
  apply agree
  intro hp
  have one (u : ℝ) (hu : |u| < a) : η u = 1 := η.one_of_mem_closedBall (by
    simpa [Metric.mem_closedBall,Real.dist_eq,η] using hu.le)
  exact h (by simp [χ,one _ hp.1,one _ hp.2])


variable {n k q : ℕ} {X Y Z : Body.{u} n} {i : Wall k q → X.X}
  {P : Pushout X Y i} {Q : Pushout X Z i}

/-- The fixed outer annulus in sharp coordinates gives a fixed annulus in
the image too, possibly thinner, by compactness of the closed inner part. -/
lemma annulus (R : Rounding P) :
    ∃ a, R.support < a ∧ a < R.radius ∧
      ∀ p ∉ square a, p ∈ R.domain ↔ p ∈ angle R.radius := by
  let B := {p : angle R.radius | |p.val.1| ≤ R.support ∧ |p.val.2| ≤ R.support}
  let m := fun p : angle R.radius => max |(R.change p).val.1| |(R.change p).val.2|
  have hc : Continuous m := by unfold m; fun_prop
  have hr := R.pos.trans R.small
  have hn : B.Nonempty := by
    refine ⟨⟨(0,0),⟨?_,?_⟩,Or.inl le_rfl⟩,?_,?_⟩ <;> simp [hr,R.pos.le]
  obtain ⟨p,_,hp⟩ := (compactAngle R R.small).exists_isMaxOn hn hc.continuousOn
  have hm : m p < R.radius := by
    have h := (Set.ext_iff.mp R.shape (R.change p).val).mp (R.change p).property
    exact max_lt h.1.1 h.1.2
  obtain ⟨a,ha,ha'⟩ := exists_between (max_lt R.small hm)
  obtain ⟨hs,hm'⟩ := max_lt_iff.mp ha
  refine ⟨a,hs,ha',?_⟩
  intro z hz
  constructor
  · intro h
    obtain ⟨b,hb⟩ := R.change.surjective ⟨z,h⟩
    have he : (R.change b).val = z := congrArg Subtype.val hb
    by_cases h' : b.val ∈ square R.support
    · have ht : m b < a := (hp (show b ∈ B from ⟨h'.1.le,h'.2.le⟩)).trans_lt hm'
      unfold m at ht
      rw [he] at ht
      exact (hz (max_lt_iff.mp ht)).elim
    · rw [← he,R.fixed _ h']
      exact b.property
  · intro h
    have he := R.fixed ⟨z,h⟩ (mt (@square_mono _ _ hs.le z) hz)
    exact (congrArg (fun w => w ∈ R.domain) he).mp (R.change ⟨z,h⟩).property

theorem compareRoundings (R : Rounding P) (S : Rounding Q) (h : R.radius = S.radius) :
    ∃ s, R.support < s ∧ S.support < s ∧ s < R.radius ∧ Related s R.domain S.domain := by
  obtain ⟨a,ha,har,ea⟩ := annulus R
  obtain ⟨b,hb,hbr,eb⟩ := annulus S
  obtain ⟨s,hs,hr⟩ := exists_between (max_lt har (hbr.trans_eq h.symm))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hs
  refine ⟨s,ha.trans h₁,hb.trans h₂,hr,?_⟩
  have eR : R.domain = domain R.radius R.graph := R.shape
  have eS : S.domain = domain R.radius S.graph := by rw [h]; exact S.shape
  rw [eR,eS]
  apply compareGraphs R.smooth S.smooth ((R.pos.trans ha).trans_le (le_max_left _ _)) hs hr
  intro p hp
  rw [← eR,← eS,ea p (mt (@square_mono _ _ (le_max_left _ _) p) hp),
    eb p (mt (@square_mono _ _ (le_max_right _ _) p) hp),h]


open Surgery.Remark

lemma mapSeam {U V : Set Plane} (e : Plane ≃ₜ Plane) (he : ContDiff ℝ ∞ e)
    {n} {A : Set (SmoothManifolds.ModelData.Euclidean n)}
    {f : A → Rim k q × U} {g : A → Rim k q × V} {x : A}
    (hg : ∀ y, (g y).1 = (f y).1 ∧ (g y).2.val = e (f y).2.val)
    (h : seamPlots k q U A f x) : seamPlots k q V A g x := by
  obtain ⟨B,ho,hx,F,hF,hEq⟩ := h
  refine ⟨B,ho,hx,fun z => ((F z).1,(F z).2.1,e (F z).2.2),
    hF.fst.prodMk (hF.snd.fst.prodMk (he.comp_contDiffOn hF.snd.snd)),?_⟩
  filter_upwards [hEq] with y hy
  simp only [hy,Function.comp_apply,(hg y).1,(hg y).2]

theorem Related.lift (h : Related s U V) (k q : ℕ) :
    ∃ b : (Rim k q × U) ≃ₜ (Rim k q × V),
      Preserves (seamPlots k q U) (seamPlots k q V) b ∧
      ∀ p, p.2.val ∉ square s → (b p).1 = p.1 ∧ (b p).2.val = p.2.val := by
  obtain ⟨e,he,hi,ho,hm⟩ := h
  let b : (Rim k q × U) ≃ₜ (Rim k q × V) :=
    (Homeomorph.refl _).prodCongr (e.subtype hm)
  refine ⟨b,?_,fun p hp => ⟨rfl,ho _ hp⟩⟩
  intro z n A f x _
  exact ⟨mapSeam e he (fun y => ⟨rfl,rfl⟩),
    mapSeam e.symm hi (fun y => ⟨rfl,(e.symm_apply_apply _).symm⟩)⟩

end JointTopology.Cancellation.StepCompare.Graph


namespace JointTopology.Cancellation.StepCompare
open HandleData SurgeryData Set Filter Topology Surgery.Remark
universe u
variable {d k q : ℕ} {A M P₁ P₂ : Closed.{u} d}
  {D : Cobordism A M} {E₁ : Cobordism A P₁} {E₂ : Cobordism A P₂}
  {N : Framing M k q}
  (T₁ : Step D.outgoing E₁.outgoing N) (T₂ : Step D.outgoing E₂.outgoing N)

/-- Relative comparison with arbitrary smooth rounding graphs in aligned
sharp coordinates, and with arbitrary topological pullbacks. -/
theorem compareAlignedPatch
    (h₁ : T₁.glue.old ∘ D.incoming.map = E₁.incoming.map)
    (h₂ : T₂.glue.old ∘ D.incoming.map = E₂.incoming.map)
    (F : D.W.X ≃ₜ D.W.X) (G : Handle k q ≃ₜ Handle k q)
    (hf : Preserves (charts D.W.smooth) (charts D.W.smooth) F)
    (hg : Preserves (handlePlots k q) (handlePlots k q) G)
    (hi : ∀ x, ⇑F =ᶠ[𝓝 (D.incoming.map x)] id)
    (e : E₁.W.X ≃ₜ E₂.W.X)
    (ho : ∀ x, e (T₁.glue.old x) = T₂.glue.old (F x))
    (hb : ∀ p, e (T₁.glue.block p) = T₂.glue.block (G p))
    (hw : ∀ y ∉ range T₁.glue.rounding.chart, y ∈ range T₁.glue.old →
      y ∈ range T₁.glue.block → CommonBand e y k q)
    (hr : T₁.glue.rounding.radius = T₂.glue.rounding.radius)
    (ht : ∀ z p q, p.val = q.val →
      e (sharp T₁.glue.rounding (z,p)) = sharp T₂.glue.rounding (z,q)) :
    ∃ H : E₁.W.X → E₂.W.X,
      IsDiffeomorphism E₁.W.smooth E₂.W.smooth H ∧
      H '' range E₁.outgoing.map = range E₂.outgoing.map ∧
      (∀ y, H y ∈ boundary E₂.W.smooth ↔ y ∈ boundary E₁.W.smooth) ∧
      ∀ x, H ∘ T₁.glue.old =ᶠ[𝓝 (D.incoming.map x)] T₂.glue.old := by
  obtain ⟨s,h₁s,h₂s,hs,hrel⟩ := Graph.compareRoundings T₁.glue.rounding T₂.glue.rounding hr
  obtain ⟨b,hb',hfix⟩ := hrel.lift k q
  let t : Corner T₁ ≃ₜ Corner T₂ := (Homeomorph.refl _).prodCongr
    ((Homeomorph.refl Plane).subtype (fun p => show p ∈ angle T₁.glue.rounding.radius ↔
      p ∈ angle T₂.glue.rounding.radius by rw [hr]))
  refine compareWithTransition T₁ T₂ e h₁ h₂ F G hf hg hi ho hb hw t b
    (fun p => ht p.1 p.2 (t p).2 rfl) hb' s hs ?_
  intro p hp
  have eq₁ : (roundMap T₁ p).2.val = p.2.val :=
    T₁.glue.rounding.fixed _ (mt (@Graph.square_mono _ _ h₁s.le _) hp)
  have eq₂ : (roundMap T₂ (t p)).2.val = p.2.val :=
    T₂.glue.rounding.fixed _ (mt (@Graph.square_mono _ _ h₂s.le _) hp)
  obtain ⟨h,h'⟩ := hfix (roundMap T₁ p) (by rwa [eq₁])
  exact Prod.ext h (Subtype.ext (h'.trans (eq₁.trans eq₂.symm)))

end JointTopology.Cancellation.StepCompare


namespace JointTopology.Cancellation.StepCompare
open HandleData SurgeryData Set Filter Topology Surgery.Remark
open scoped ContDiff
universe u
set_option maxHeartbeats 700000
namespace Graph

/-- A single change of the sharp angle usable on every intermediate square. -/
structure Model (s m : ℝ) where
  g : ℝ → ℝ
  smooth : ContDiff ℝ ∞ g
  H : Plane → Plane
  agree : ∀ r, s < r → r ≤ m → ∀ p ∉ square s, p ∈ angle r ↔ p ∈ domain r g
  fixed : ∀ p ∈ angle m, p ∉ square s → H p = p
  restrict : ∀ r, s < r → r ≤ m → ∃ h : angle r ≃ₜ domain r g,
    ∀ p, (h p).val = H p.val

lemma modelExists {s m : ℝ} (hs : 0 < s) (hm : s < m) : Nonempty (Model s m) := by
  obtain ⟨g,hg,ha,⟨h,hf,_⟩,_⟩ := Corners.round_product.{0} false m s hs hm
  change (angle m) ≃ₜ domain m g at h
  change ∀ p ∉ square s, p ∈ angle m ↔ p ∈ domain m g at ha
  let H := Function.extend (@Subtype.val Plane (angle m)) (Subtype.val ∘ h) id
  have he (p : angle m) : H p.val = (h p).val :=
    Subtype.val_injective.extend_apply _ _ p
  refine ⟨⟨g,hg,H,?_,?_,?_⟩⟩
  · intro r _ hr p hp
    constructor
    · exact fun a => ⟨a.1,((ha p hp).mp ⟨square_mono hr a.1,a.2⟩).2⟩
    · exact fun a => ⟨a.1,((ha p hp).mpr ⟨square_mono hr a.1,a.2⟩).2⟩
  · exact fun p hp hz => (he ⟨p,hp⟩).trans (hf _ hz)
  intro r hr hmr
  have iff (p : angle m) : p.val ∈ square r ↔ (h p).val ∈ square r := by
    by_cases hp : p.val ∈ square s
    · refine iff_of_true (square_mono hr.le hp) ?_
      by_contra hn
      have hout := mt (@square_mono _ _ hr.le (h p).val) hn
      let b : angle m := ⟨(h p).val,(ha _ hout).mpr (h p).property⟩
      have eq : b = p := h.injective (Subtype.ext (hf b hout))
      exact hout (show b.val ∈ square s by rwa [eq])
    · rw [show (h p).val = p.val from hf p hp]
  let j : angle r → angle m := fun p => ⟨p.val,square_mono hmr p.property.1,p.property.2⟩
  let k : domain r g → domain m g := fun p => ⟨p.val,square_mono hmr p.property.1,p.property.2⟩
  have cj : Continuous j := continuous_subtype_val.subtype_mk _
  have ck : Continuous k := continuous_subtype_val.subtype_mk _
  let f : angle r → domain r g := fun p =>
    ⟨(h (j p)).val,(iff _).mp p.property.1,(h (j p)).property.2⟩
  let l : domain r g → angle r := fun p =>
    ⟨(h.symm (k p)).val,(iff _).mpr (by rw [h.apply_symm_apply]; exact p.property.1),
      (h.symm (k p)).property.2⟩
  have lf (p : angle r) : l (f p) = p :=
    Subtype.ext (congrArg (@Subtype.val Plane (angle m)) (h.symm_apply_apply (j p)))
  have fl (p : domain r g) : f (l p) = p :=
    Subtype.ext (congrArg (@Subtype.val Plane (domain m g)) (h.apply_symm_apply (k p)))
  exact ⟨⟨⟨f,l,lf,fl⟩,(continuous_subtype_val.comp (h.continuous.comp cj)).subtype_mk _,
    (continuous_subtype_val.comp (h.symm.continuous.comp ck)).subtype_mk _⟩,
    fun p => (he (j p)).symm⟩

end Graph


variable {n k q : ℕ} {W Y Z : Body.{u} n} {a : Wall k q → W.X}
  {P : Pushout W Y a} {Q : Pushout W Z a}
  (R : Rounding P)
abbrev Patch (R : Rounding P) := Rim k q × angle R.radius

lemma sharp_open : IsOpenEmbedding (sharp R) :=
  R.product.1.comp ((Homeomorph.refl _).prodCongr R.change).isOpenEmbedding

def readPatch (R : Rounding P) (H : Plane → Plane) (p : Patch R) :=
  (p.1.1.val,p.1.2.val,H p.2.val)

/-- Plot tests with the angular sector read through a chosen plane map.
Outside the chart this uses the unchanged smooth germs. -/
def sectorPlots (R : Rounding P) (H : Plane → Plane) : Plots Y.X :=
  fun B f x =>
    (f x ∉ range (sharp R) → charts Y.smooth B f x) ∧
    (f x ∈ range (sharp R) → ∃ g : B → Patch R,
      ContinuousAt g x ∧ sharp R ∘ g =ᶠ[𝓝 x] f ∧ ambient (readPatch R H) B g x)

variable {m : ℕ} {B : Set (SmoothManifolds.ModelData.Euclidean m)} {x : B} {f : B → Y.X}

lemma patchLift (hc : ContinuousAt f x) (hx : f x ∈ range (sharp R)) :
    ∃ g : B → Patch R, ContinuousAt g x ∧ sharp R ∘ g =ᶠ[𝓝 x] f := by
  let : Nonempty (Patch R) := ⟨hx.choose⟩
  let g := Function.invFun (sharp R) ∘ f
  have he : sharp R ∘ g =ᶠ[𝓝 x] f := by
    filter_upwards [hc.preimage_mem_nhds ((sharp_open R).isOpen_range.mem_nhds hx)]
      with y hy using Function.invFun_eq hy
  exact ⟨g,(sharp_open R).isEmbedding.continuousAt_iff.mpr (hc.congr he.symm),he⟩

lemma realizeSector (ψ : Y.X ≃ₜ Y.X) (H : Plane → Plane)
    (h₁ : ∀ y ∉ range (sharp R), ⇑ψ =ᶠ[𝓝 y] id)
    (h₂ : Preserves (ambient (readPatch R H)) (charts Y.smooth) (ψ ∘ sharp R)) :
    Preserves (sectorPlots R H) (charts Y.smooth) ψ := by
  intro _ m B f x _
  by_cases hx : f x ∈ range (sharp R)
  · constructor
    · intro h
      obtain ⟨g,_,he,hg⟩ := h.2 hx
      exact CollarComparison.charts_congr ((h₂ _ m B g x rfl).mp hg) (he.fun_comp ψ)
    · intro h
      have hc : ContinuousAt f x := by
        simpa only [← Function.comp_assoc,Homeomorph.symm_comp_self,Function.id_comp] using
          ψ.symm.continuous.continuousAt.comp h.1
      obtain ⟨g,hc',he⟩ := patchLift R hc hx
      exact ⟨fun hn => (hn hx).elim,fun _ =>
        ⟨g,hc',he,(h₂ _ m B g x rfl).mpr (CollarComparison.charts_congr h (he.symm.fun_comp ψ))⟩⟩
  · have he (hc : ContinuousAt f x) : ψ ∘ f =ᶠ[𝓝 x] f := (h₁ _ hx).comp_tendsto hc
    constructor
    · intro h
      exact CollarComparison.charts_congr (h.1 hx) (he (h.1 hx).1).symm
    · intro h
      have hc : ContinuousAt f x := by
        simpa only [← Function.comp_assoc,Homeomorph.symm_comp_self,Function.id_comp] using
          ψ.symm.continuous.continuousAt.comp h.1
      exact ⟨fun _ => CollarComparison.charts_congr h (he hc),fun hp => (hx hp).elim⟩


theorem normalizeSector (hY : CompactSpace Y.X) {s L : ℝ} (C : Graph.Model s L)
    (hs : s < R.radius) (hr : R.radius ≤ L) :
    ∃ ψ : Y.X ≃ₜ Y.X, Preserves (sectorPlots R C.H) (charts Y.smooth) ψ ∧
      ∀ y ∉ range (sharp R), ⇑ψ =ᶠ[𝓝 y] id := by
  let : T2Space Y.X := Y.smooth.topologicalManifold.hausdorff
  obtain ⟨a,ha,har,ea⟩ := Graph.annulus R
  obtain ⟨t,ht,htr⟩ := exists_between (max_lt har hs)
  have rel : Graph.Related t (Graph.domain R.radius C.g) R.domain := by
    have eg : R.domain = Graph.domain R.radius R.graph := R.shape
    rw [eg]
    apply Graph.compareGraphs C.smooth R.smooth
      ((R.pos.trans ha).trans_le (le_max_left _ _)) ht htr
    intro p hp
    rw [← eg,ea p (mt (@Graph.square_mono _ _ (le_max_left _ _) p) hp)]
    exact (C.agree _ hs hr p (mt (@Graph.square_mono _ _ (le_max_right _ _) p) hp)).symm
  obtain ⟨b,hb,hfix⟩ := rel.lift k q
  obtain ⟨h,he⟩ := C.restrict R.radius hs hr
  let j := (Homeomorph.refl (Rim k q)).prodCongr h
  let l := R.chart ∘ b ∘ j
  have hl : IsOpenEmbedding l := R.product.1.comp (b.isOpenEmbedding.comp j.isOpenEmbedding)
  have hR : range (Homeomorph.refl Y.X ∘ sharp R) = range l := by
    change range (sharp R) = range (R.chart ∘ b ∘ j)
    rw [sharp_range,range_comp,range_comp,j.surjective.range_eq,image_univ,
      b.surjective.range_eq,image_univ]
  have eq (p : Patch R) (hp : sharp R p ∉ inner R t) : l p = Homeomorph.refl _ (sharp R p) := by
    have hout : p.2.val ∉ square t := fun h => hp ⟨p,⟨h.1.le,h.2.le⟩,rfl⟩
    have hh : (j p).2.val = p.2.val :=
      (he p.2).trans (C.fixed _ ⟨Graph.square_mono hr p.2.property.1,p.2.property.2⟩
        (mt (@Graph.square_mono _ _ (max_lt_iff.mp ht).2.le _) hout))
    obtain ⟨h₀,h₁⟩ := hfix (j p) (by rwa [hh])
    have h₂ := R.fixed p.2 (mt (@Graph.square_mono _ _ (ha.trans (max_lt_iff.mp ht).1).le _) hout)
    exact congrArg R.chart (Prod.ext h₀ (Subtype.ext (h₁.trans (hh.trans h₂.symm))))
  have hsub : inner R t ⊆ range (sharp R) := by rw [sharp_range]; exact inner_subset _ _
  obtain ⟨ψ,hψ,hout⟩ := replaceChart (Homeomorph.refl _) (sharp_open R) hl hR
    (inner_closed R htr) hsub eq
  have hoff (y) (hy : y ∉ range (sharp R)) : ⇑ψ =ᶠ[𝓝 y] id := by
    filter_upwards [(inner_closed R htr).isOpen_compl.mem_nhds (mt (@hsub y) hy)]
      with z hz using hout _ hz
  refine ⟨ψ,realizeSector R ψ C.H hoff ?_,hoff⟩
  rw [hψ]
  have hj : Preserves (ambient (readPatch R C.H)) (seamPlots k q _) j := by
    intro p n B f x _
    have eq : (fun p : Rim k q × Graph.domain R.radius C.g => (p.1.1.val,p.1.2.val,p.2.val)) ∘
        (j ∘ f) = readPatch R C.H ∘ f := by
      funext y
      exact congrArg (fun u => ((f y).1.1.val,(f y).1.2.val,u)) (he (f y).2)
    unfold seamPlots ambient
    dsimp only
    rw [eq]
  exact Preserves.comp R.product.2 (hb.comp hj)


lemma sector_cont {H : Plane → Plane} (h : sectorPlots R H B f x) : ContinuousAt f x := by
  by_cases hx : f x ∈ range (sharp R)
  · obtain ⟨g,hg,he,_⟩ := h.2 hx
    exact ((sharp_open R).continuous.continuousAt.comp hg).congr he
  exact (h.1 hx).1

lemma sector_lift {H : Plane → Plane} (h : sectorPlots R H B f x)
    {g : B → Patch R} (he : sharp R ∘ g =ᶠ[𝓝 x] f) :
    ambient (readPatch R H) B g x := by
  obtain ⟨l,_,hl,hp⟩ := h.2 ⟨g x,he.eq_of_nhds⟩
  have heq : l =ᶠ[𝓝 x] g := (hl.trans he.symm).mono fun _ hh => (sharp_open R).injective hh
  obtain ⟨V,ho,hx,G,hG,he'⟩ := hp
  exact ⟨V,ho,hx,G,hG,he'.trans (heq.fun_comp _)⟩

lemma unchangedOutside {s L : ℝ} (C : Graph.Model s L) (hr : R.radius ≤ L)
    (hy : f x ∉ inner R s) :
    sectorPlots R C.H B f x ↔ sectorPlots R id B f x := by
  apply and_congr Iff.rfl
  apply imp_congr_right
  intro _
  apply exists_congr
  intro g
  apply and_congr_right
  intro hg
  apply and_congr_right
  intro he
  have ha : ¬ (|(g x).2.val.1| ≤ s ∧ |(g x).2.val.2| ≤ s) := fun h =>
    hy ⟨g x,h,he.eq_of_nhds⟩
  have hc : IsClosed {p : Patch R | |p.2.val.1| ≤ s ∧ |p.2.val.2| ≤ s} :=
    (isClosed_le (show Continuous (fun p : Patch R => |p.2.val.1|) by fun_prop) (continuous_const (y := s))).inter (isClosed_le (show Continuous (fun p : Patch R => |p.2.val.2|) by fun_prop) (continuous_const (y := s)))
  have eq : readPatch R C.H ∘ g =ᶠ[𝓝 x] readPatch R id ∘ g := by
    filter_upwards [hg.preimage_mem_nhds (hc.isOpen_compl.mem_nhds ha)] with y h
    have e := C.fixed (g y).2.val ⟨Graph.square_mono hr (g y).2.property.1,(g y).2.property.2⟩
      (fun h' => h ⟨h'.1.le,h'.2.le⟩)
    simp only [Function.comp_apply,readPatch,e,id_eq]
  constructor
  · rintro ⟨V,ho,hx,G,hG,h'⟩
    exact ⟨V,ho,hx,G,hG,h'.trans eq⟩
  · rintro ⟨V,ho,hx,G,hG,h'⟩
    exact ⟨V,ho,hx,G,hG,h'.trans eq.symm⟩

variable (S : Rounding Q)

def Aligned (e : Y.X ≃ₜ Z.X) (r : ℝ) : Prop :=
  ∀ z (p : angle R.radius) (q : angle S.radius), p.val ∈ square r → p.val = q.val →
    e (sharp R (z,p)) = sharp S (z,q)

lemma aligned_test {e : Y.X ≃ₜ Z.X} {s r : ℝ} (h : Aligned R S e r)
    (hs : s < r) (hr : r ≤ S.radius) (hy : f x ∈ inner R s)
    (H : Plane → Plane) (hf : sectorPlots R H B f x) :
    sectorPlots S H B (e ∘ f) x := by
  obtain ⟨p,hp,ep⟩ := hy
  let q : angle S.radius :=
    ⟨p.2.val,⟨hp.1.trans_lt (hs.trans_le hr),hp.2.trans_lt (hs.trans_le hr)⟩,p.2.property.2⟩
  have hmem : (e ∘ f) x ∈ range (sharp S) :=
    ⟨(p.1,q),(h _ p.2 q ⟨hp.1.trans_lt hs,hp.2.trans_lt hs⟩ rfl).symm.trans (congrArg e ep)⟩
  obtain ⟨g,hg,he,ht⟩ := hf.2 ⟨p,ep⟩
  obtain ⟨l,hl,hel⟩ := patchLift S (e.continuous.continuousAt.comp (sector_cont R hf)) hmem
  refine ⟨fun hn => (hn hmem).elim,fun _ => ⟨l,hl,hel,?_⟩⟩
  have eg : g x = p := (sharp_open R).injective (he.eq_of_nhds.trans ep.symm)
  have hu : IsOpen {b : Patch R | b.2.val ∈ square r} :=
    (isOpen_lt (show Continuous (fun p : Patch R => |p.2.val.1|) by fun_prop) (continuous_const (y := r))).inter (isOpen_lt (show Continuous (fun p : Patch R => |p.2.val.2|) by fun_prop) (continuous_const (y := r)))
  have hv : g x ∈ {b : Patch R | b.2.val ∈ square r} := by
    rw [eg]; exact ⟨hp.1.trans_lt hs,hp.2.trans_lt hs⟩
  have eq : readPatch R H ∘ g =ᶠ[𝓝 x] readPatch S H ∘ l := by
    filter_upwards [hg.preimage_mem_nhds (hu.mem_nhds hv),he,hel] with y hy hey hly
    let b : angle S.radius := ⟨(g y).2.val,Graph.square_mono hr hy,(g y).2.property.2⟩
    have ey : l y = ((g y).1,b) := (sharp_open S).injective
      ((hly.trans (congrArg e hey.symm)).trans (h _ _ b hy rfl))
    rw [Function.comp_apply,Function.comp_apply,ey]
    rfl
  obtain ⟨V,ho,hx,G,hG,h'⟩ := ht
  exact ⟨V,ho,hx,G,hG,h'.trans eq⟩


lemma aligned_symm {e : Y.X ≃ₜ Z.X} {r : ℝ} (h : Aligned R S e r) : Aligned S R e.symm r :=
  fun z p q hp eq => e.symm_apply_eq.mpr (h z q p (eq ▸ hp) eq.symm).symm

lemma aligned_inner {e : Y.X ≃ₜ Z.X} {s r : ℝ} (h : Aligned R S e r)
    (hs : s < r) (hr : r ≤ S.radius) {y} (hy : y ∈ inner R s) :
    e y ∈ inner S s := by
  obtain ⟨p,hp,rfl⟩ := hy
  let q : angle S.radius :=
    ⟨p.2.val,⟨hp.1.trans_lt (hs.trans_le hr),hp.2.trans_lt (hs.trans_le hr)⟩,p.2.property.2⟩
  exact ⟨(p.1,q),hp,(h _ _ q ⟨hp.1.trans_lt hs,hp.2.trans_lt hs⟩ rfl).symm⟩

lemma aligned_preserves {e : Y.X ≃ₜ Z.X} {s r L : ℝ} (C : Graph.Model s L)
    (h : Aligned R S e r) (hs : s < r)
    (hr : r ≤ R.radius) (hr' : r ≤ S.radius) (hL : R.radius ≤ L) (hL' : S.radius ≤ L)
    (he : Preserves (sectorPlots R id) (sectorPlots S id) e) :
    Preserves (sectorPlots R C.H) (sectorPlots S C.H) e := by
  intro y n B f x hx
  by_cases hy : f x ∈ inner R s
  · refine ⟨aligned_test R S h hs hr' hy C.H,fun hf => ?_⟩
    have ht := aligned_test S R (aligned_symm R S h) hs hr
      (f := e ∘ f) (aligned_inner R S h hs hr' hy) C.H hf
    rwa [← Function.comp_assoc,Homeomorph.symm_comp_self,Function.id_comp] at ht
  · have hy' : (e ∘ f) x ∉ inner S s := by
      intro hz
      have hh := aligned_inner S R (aligned_symm R S h) hs hr hz
      rw [Function.comp_apply,Homeomorph.symm_apply_apply] at hh
      exact hy hh
    exact (unchangedOutside R C hL hy).trans
      ((he y n B f x hx).trans (unchangedOutside S C hL' hy').symm)

variable {d : ℕ} {A M P₁ P₂ : Closed.{u} d}
  {D : Cobordism A M} {E₁ : Cobordism A P₁} {E₂ : Cobordism A P₂}
  {N : Framing M k q}
  (T₁ : Step D.outgoing E₁.outgoing N) (T₂ : Step D.outgoing E₂.outgoing N)

/-- It suffices to match the sharp structures and the given product charts
on an arbitrarily small square. The original supports and graph shapes
are independent of that square. -/
theorem compareFromSharp
    (h₁ : T₁.glue.old ∘ D.incoming.map = E₁.incoming.map)
    (h₂ : T₂.glue.old ∘ D.incoming.map = E₂.incoming.map)
    (e : E₁.W.X ≃ₜ E₂.W.X)
    (hi : ∀ x, e ∘ T₁.glue.old =ᶠ[𝓝 (D.incoming.map x)] T₂.glue.old)
    (he : Preserves (sectorPlots T₁.glue.rounding id) (sectorPlots T₂.glue.rounding id) e)
    (r : ℝ) (hr : 0 < r) (hr₁ : r ≤ T₁.glue.rounding.radius)
    (hr₂ : r ≤ T₂.glue.rounding.radius)
    (ha : Aligned T₁.glue.rounding T₂.glue.rounding e r) :
    ∃ H : E₁.W.X → E₂.W.X,
      IsDiffeomorphism E₁.W.smooth E₂.W.smooth H ∧
      H '' range E₁.outgoing.map = range E₂.outgoing.map ∧
      (∀ y, H y ∈ boundary E₂.W.smooth ↔ y ∈ boundary E₁.W.smooth) ∧
      ∀ x, H ∘ T₁.glue.old =ᶠ[𝓝 (D.incoming.map x)] T₂.glue.old := by
  obtain ⟨s,hs,hsr⟩ := exists_between hr
  let L := max T₁.glue.rounding.radius T₂.glue.rounding.radius
  have hl₁ : T₁.glue.rounding.radius ≤ L := le_max_left _ _
  have hl₂ : T₂.glue.rounding.radius ≤ L := le_max_right _ _
  obtain ⟨C⟩ := Graph.modelExists hs (hsr.trans_le (hr₁.trans hl₁))
  obtain ⟨f,hf,fo⟩ := normalizeSector T₁.glue.rounding E₁.compact C (hsr.trans_le hr₁) hl₁
  obtain ⟨g,hg,go⟩ := normalizeSector T₂.glue.rounding E₂.compact C (hsr.trans_le hr₂) hl₂
  let H := f.symm.trans (e.trans g)
  have hm : Preserves (charts E₁.W.smooth) (charts E₂.W.smooth) H :=
    hg.comp ((aligned_preserves _ _ C ha hsr hr₁ hr₂ hl₁ hl₂ he).comp hf.inv)
  have hin (x) : H ∘ T₁.glue.old =ᶠ[𝓝 (D.incoming.map x)] T₂.glue.old := by
    have hF := (fo _ (show T₁.glue.old (D.incoming.map x) ∉ range (sharp T₁.glue.rounding) by
      rw [sharp_range]; exact incoming_off_chart T₁ x)).comp_tendsto
        T₁.glue.oldEmb.continuous.continuousAt
    have hG := (go _ (show T₂.glue.old (D.incoming.map x) ∉ range (sharp T₂.glue.rounding) by
      rw [sharp_range]; exact incoming_off_chart T₂ x)).comp_tendsto
        T₂.glue.oldEmb.continuous.continuousAt
    filter_upwards [hF,hG,hi x] with y fy gy ey
    change f (T₁.glue.old y) = T₁.glue.old y at fy
    change e (T₁.glue.old y) = T₂.glue.old y at ey
    change g (e (f.symm (T₁.glue.old y))) = _
    rw [f.symm_apply_eq.mpr fy.symm,ey]
    exact gy
  obtain ⟨hd,ho,hb⟩ := finish T₁ T₂ h₁ h₂ H hm hin
  exact ⟨H,hd,ho,hb,hin⟩

end JointTopology.Cancellation.StepCompare


namespace JointTopology.Cancellation.StepCompare
open HandleData SurgeryData Set Filter Topology Surgery.Remark
universe u v w
set_option maxHeartbeats 700000

/-- Properties of the plot predicates used to check local charts. -/
structure LocalTests {X : Type v} [TopologicalSpace X] (T : Plots X) : Prop where
  cont : ∀ {m} {B : Set (SmoothManifolds.ModelData.Euclidean m)} {x : B} {f : B → X},
    T B f x → ContinuousAt f x
  congr : ∀ {m} {B : Set (SmoothManifolds.ModelData.Euclidean m)} {x : B} {f g : B → X},
    T B f x → f =ᶠ[𝓝 x] g → T B g x

variable {n k q : ℕ} {W Y Z : Body.{u} n} {a : Wall k q → W.X}
  {P : Pushout W Y a} {Q : Pushout W Z a}
  (R : Rounding P)

lemma sector_local (H : Plane → Plane) : LocalTests (sectorPlots R H) where
  cont := sector_cont R
  congr := by
    intro m B x f g h he
    constructor
    · intro hg
      exact CollarComparison.charts_congr (h.1 (by rwa [he.eq_of_nhds])) he
    · intro hg
      obtain ⟨l,hl,he',hp⟩ := h.2 (by rwa [he.eq_of_nhds])
      exact ⟨l,hl,he'.trans he,hp⟩

lemma chart_local (W : Body.{u} n) : LocalTests (charts W.smooth) :=
  ⟨fun h => h.1, fun h he => CollarComparison.charts_congr h he⟩

lemma handle_local (k q : ℕ) : LocalTests (handlePlots k q) where
  cont := by
    intro m B x f h
    obtain ⟨U,ho,hx,G,hG,he⟩ := h
    have hc := ((hG.continuousOn.continuousAt (ho.mem_nhds hx)).comp
      (continuous_subtype_val.continuousAt (x := x))).congr he
    exact (IsInducing.subtypeVal.continuousAt_iff.mpr hc.fst).prodMk_nhds
      (IsInducing.subtypeVal.continuousAt_iff.mpr hc.snd)
  congr := by
    rintro m B x f g ⟨U,ho,hx,G,hG,he⟩ hg
    exact ⟨U,ho,hx,G,hG,he.trans (hg.fun_comp _)⟩

lemma transferTest {X : Type v} {A : Type w} [TopologicalSpace A]
    {B : Type*} [TopologicalSpace B] {T : Plots X} {L : Plots A} {M : Plots B}
    (hL : LocalTests L) (hM : LocalTests M)
    {j : X → A} {e : A → B} {p : X}
    (he : IsEmbedding e) (hj : Function.Injective j) (hr : range j ∈ 𝓝 (j p))
    (h₁ : matchesAt T L j p) (h₂ : matchesAt T M (e ∘ j) p) :
    matchesAt L M e (j p) := by
  intro m D f x hx
  by_cases hc : ContinuousAt f x
  · let : Nonempty X := ⟨p⟩
    let g := Function.invFun j ∘ f
    have hgp : g x = p := by
      unfold g
      rw [Function.comp_apply,hx,Function.leftInverse_invFun hj p]
    have hg : j ∘ g =ᶠ[𝓝 x] f := by
      filter_upwards [hc.preimage_mem_nhds (show range j ∈ 𝓝 (f x) by rwa [hx])]
        with y hy using Function.invFun_eq hy
    have h := (h₁ m D g x hgp).symm.trans (h₂ m D g x hgp)
    exact ⟨fun a => hM.congr (h.mp (hL.congr a hg.symm)) (hg.fun_comp e),
      fun a => hL.congr (h.mpr (hM.congr a (hg.symm.fun_comp e))) hg⟩
  · exact iff_of_false (fun h => hc (hL.cont h))
      (fun h => hc (he.continuousAt_iff.mpr (hM.cont h)))

lemma sharp_test : Preserves (seamPlots k q (angle R.radius)) (sectorPlots R id) (sharp R) := by
  intro p m B f x _
  constructor
  · intro hf
    have hc : ContinuousAt f x := by
      obtain ⟨U,ho,hx,G,hG,he⟩ := hf
      have h := ((hG.continuousOn.continuousAt (ho.mem_nhds hx)).comp
        (continuous_subtype_val.continuousAt (x := x))).congr he
      exact ((IsInducing.subtypeVal.continuousAt_iff.mpr h.fst).prodMk_nhds
        (IsInducing.subtypeVal.continuousAt_iff.mpr h.snd.fst)).prodMk_nhds
          (IsInducing.subtypeVal.continuousAt_iff.mpr h.snd.snd)
    exact ⟨fun hn => (hn ⟨f x,rfl⟩).elim,fun _ => ⟨f,hc,EventuallyEq.rfl,hf⟩⟩
  · exact fun h => sector_lift R h (g := f) EventuallyEq.rfl

lemma side_test {X : Type v} [TopologicalSpace X] {T : Plots X} {U : Set Plane}
    {j : Rim k q × U → X} {i : X → Y.X}
    (ht : LocalTests T) (hi : IsEmbedding i)
    (hj : openProduct (seamPlots k q U) T j)
    (hU : U ⊆ angle R.radius)
    (eq : ∀ p, i (j p) = sharp R (p.1,⟨p.2.val,hU p.2.property⟩))
    (p : Rim k q × U) : matchesAt T (sectorPlots R id) i (j p) := by
  apply transferTest ht (sector_local R id) hi hj.1.injective
    (hj.1.isOpen_range.mem_nhds ⟨p,rfl⟩) (hj.2 p)
  let b : Rim k q × U → Patch R := fun p => (p.1,⟨p.2.val,hU p.2.property⟩)
  rw [show i ∘ j = sharp R ∘ b from funext eq]
  exact fun m B f x _ => sharp_test R _ m B (b ∘ f) x rfl


lemma inSector (p : Patch R) :
    (0 ≤ p.2.val.1 → sharp R p ∈ range P.old) ∧
    (p.2.val.1 ≤ 0 → 0 ≤ p.2.val.2 → sharp R p ∈ range P.block) := by
  exact ⟨fun h => ⟨_,R.oldChart (p.1,⟨p.2.val,p.2.property.1,h⟩)⟩,
    fun h h' => ⟨_,R.blockChart (p.1,⟨p.2.val,p.2.property.1,h,h'⟩)⟩⟩

lemma outside_test {y : Y.X} (hy : y ∉ range (sharp R))
    {m} {B : Set (SmoothManifolds.ModelData.Euclidean m)} {f : B → Y.X} {x : B}
    (hx : f x = y) : sectorPlots R id B f x ↔ charts Y.smooth B f x := by
  subst y
  exact ⟨fun h => h.1 hy,fun h => ⟨fun _ => h,fun hn => (hy hn).elim⟩⟩

lemma off_zone {y : Y.X} (hy : y ∉ range (sharp R)) : y ∉ R.zone := by
  rw [sharp_range] at hy
  exact fun ⟨x,_,hx⟩ => hy ⟨x,hx⟩

lemma sharp_old (A : Attachment W Y a) (x : W.X) (hx : x ∉ range a) :
    matchesAt (charts W.smooth) (sectorPlots A.rounding id) A.old x := by
  by_cases hy : A.old x ∈ range (sharp A.rounding)
  · obtain ⟨p,hp⟩ := hy
    have h : 0 ≤ p.2.val.1 := by
      by_contra hn
      obtain ⟨b,hb⟩ := (inSector A.rounding p).2 (le_of_not_ge hn) (p.2.property.2.resolve_left hn)
      obtain ⟨z,hz,_⟩ := (A.meet x b).mp (hb.trans hp).symm
      exact hx ⟨z,hz⟩
    let l : Rim k q × leftHalf A.rounding.radius := (p.1,⟨p.2.val,p.2.property.1,h⟩)
    have hl : A.rounding.left l = x :=
      A.oldEmb.injective ((A.rounding.oldChart l).trans hp)
    rw [← hl]
    exact side_test A.rounding (chart_local W) A.oldEmb A.rounding.leftProduct
      (fun _ h => ⟨h.1,.inl h.2⟩) A.rounding.oldChart l
  · intro m B f b e
    exact (A.original x (off_zone _ hy) hx m B f b e).trans
      (outside_test A.rounding hy (congrArg A.old e : (A.old ∘ f) b = _)).symm

lemma sharp_block (A : Attachment W Y a) (x : Handle k q) (hx : x ∉ range wall) :
    matchesAt (handlePlots k q) (sectorPlots A.rounding id) A.block x := by
  by_cases hy : A.block x ∈ range (sharp A.rounding)
  · obtain ⟨p,hp⟩ := hy
    have h : ¬ 0 ≤ p.2.val.1 := by
      intro h
      obtain ⟨b,hb⟩ := (inSector A.rounding p).1 h
      obtain ⟨z,_,hz⟩ := (A.meet b x).mp (hb.trans hp)
      exact hx ⟨z,hz⟩
    let l : Rim k q × quadrant A.rounding.radius :=
      (p.1,⟨p.2.val,p.2.property.1,le_of_not_ge h,p.2.property.2.resolve_left h⟩)
    have hl : A.rounding.right l = x :=
      A.blockEmb.injective ((A.rounding.blockChart l).trans hp)
    rw [← hl]
    exact side_test A.rounding (handle_local k q) A.blockEmb A.rounding.rightProduct
      (fun _ h => ⟨h.1,.inr h.2.2⟩) A.rounding.blockChart l
  · intro m B f b e
    exact (A.added x (off_zone _ hy) hx m B f b e).trans
      (outside_test A.rounding hy (congrArg A.block e : (A.block ∘ f) b = _)).symm

/-- Checking the sharp comparison reduces to the attaching wall alone. -/
theorem sharp_preserves (A : Attachment W Y a) (B : Attachment W Z a)
    (hw : CompactSpace W.X)
    (F : W.X ≃ₜ W.X) (G : Handle k q ≃ₜ Handle k q)
    (hf : Preserves (charts W.smooth) (charts W.smooth) F)
    (hg : Preserves (handlePlots k q) (handlePlots k q) G)
    (e : Y.X ≃ₜ Z.X)
    (ho : ∀ x, e (A.old x) = B.old (F x)) (hb : ∀ p, e (A.block p) = B.block (G p))
    (hs : ∀ z, matchesAt (sectorPlots A.rounding id) (sectorPlots B.rounding id) e (A.old (a z))) :
    Preserves (sectorPlots A.rounding id) (sectorPlots B.rounding id) e := by
  intro y
  obtain ⟨x|x,rfl⟩ := A.quotientMap.surjective y
  · by_cases hx : x ∈ range a
    · obtain ⟨z,rfl⟩ := hx
      exact hs z
    have fx : F x ∉ range a := by
      rintro ⟨z,hz⟩
      obtain ⟨p,hp⟩ := G.surjective (wall z)
      have eq := e.injective ((ho x).trans (((B.meet _ _).mpr ⟨z,hz,hp.symm⟩).trans (hb p).symm))
      obtain ⟨t,ht,_⟩ := (A.meet _ _).mp eq
      exact hx ⟨t,ht⟩
    apply transferTest (sector_local _ _) (sector_local _ _) e.isEmbedding A.oldEmb.injective
      (old_neighborhood _ _ hx) (sharp_old A x hx)
    rw [show e ∘ A.old = B.old ∘ F from funext ho]
    intro m s g b h
    exact (hf _ m s g b h).trans (sharp_old B _ fx m s (F ∘ g) b (congrArg F h))
  · by_cases hx : x ∈ range wall
    · obtain ⟨z,rfl⟩ := hx
      change matchesAt _ _ _ (A.block (wall z))
      rw [← (A.meet (a z) _).mpr ⟨z,rfl,rfl⟩]
      exact hs z
    have gx : G x ∉ range wall := by
      rintro ⟨z,hz⟩
      obtain ⟨p,hp⟩ := F.surjective (a z)
      have eq := e.injective ((ho p).trans (((B.meet _ _).mpr ⟨z,hp.symm,hz⟩).trans (hb x).symm))
      obtain ⟨t,_,ht⟩ := (A.meet _ _).mp eq
      exact hx ⟨t,ht⟩
    apply transferTest (sector_local _ _) (sector_local _ _) e.isEmbedding A.blockEmb.injective
      (block_neighborhood _ hw _ hx) (sharp_block A x hx)
    rw [show e ∘ A.block = B.block ∘ G from funext hb]
    intro m s g b h
    exact (hg _ m s g b h).trans (sharp_block B _ gx m s (G ∘ g) b (congrArg G h))


lemma aligned_at (S : Rounding Q) {e : Y.X ≃ₜ Z.X} {r s : ℝ}
    (ha : Aligned R S e r) (hs : s < r) (hr₁ : r ≤ R.radius) (hr₂ : r ≤ S.radius)
    {y} (hy : y ∈ inner R s) :
    matchesAt (sectorPlots R id) (sectorPlots S id) e y := by
  intro n B f x hx
  subst y
  refine ⟨aligned_test R S ha hs hr₂ hy id,fun hf => ?_⟩
  have ht := aligned_test S R (aligned_symm R S ha) hs hr₁
    (f := e ∘ f) (aligned_inner R S ha hs hr₂ hy) id hf
  rwa [← Function.comp_assoc,Homeomorph.symm_comp_self,Function.id_comp] at ht

/-- A change of the two summands, already matched in product coordinates
near the rim. Smooth matching across the open wall is a separate condition. -/
structure Identification (A : Attachment W Y a) (B : Attachment W Z a) where
  old : W.X ≃ₜ W.X
  block : Handle k q ≃ₜ Handle k q
  oldSmooth : Preserves (charts W.smooth) (charts W.smooth) old
  blockSmooth : Preserves (handlePlots k q) (handlePlots k q) block
  e : Y.X ≃ₜ Z.X
  onOld : ∀ x, e (A.old x) = B.old (old x)
  onBlock : ∀ p, e (A.block p) = B.block (block p)
  radius : ℝ
  pos : 0 < radius
  small₁ : radius ≤ A.rounding.radius
  small₂ : radius ≤ B.rounding.radius
  align : Aligned A.rounding B.rounding e radius

namespace Identification
variable {A : Attachment W Y a} {B : Attachment W Z a} (I : Identification A B)

def Good (z : Wall k q) : Prop :=
  matchesAt (sectorPlots A.rounding id) (sectorPlots B.rounding id) I.e (A.old (a z))

def nearRim : Set (Wall k q) :=
  (A.old ∘ a) ⁻¹' (sharp A.rounding '' {p | p.2.val ∈ square I.radius})

theorem nearRim_open : IsOpen I.nearRim := by
  have ho : IsOpen {p : Patch A.rounding | p.2.val ∈ square I.radius} :=
    (isOpen_lt (show Continuous (fun p : Patch A.rounding => |p.2.val.1|) by fun_prop)
      (continuous_const (y := I.radius))).inter
    (isOpen_lt (show Continuous (fun p : Patch A.rounding => |p.2.val.2|) by fun_prop)
      (continuous_const (y := I.radius)))
  exact ((sharp_open A.rounding).isOpenMap _ ho).preimage
    (A.oldEmb.continuous.comp A.foot.2.2.1.continuous)

theorem nearRim_good {z} (hz : z ∈ I.nearRim) : I.Good z := by
  obtain ⟨p,hp,he⟩ := hz
  apply aligned_at _ _ I.align (max_lt hp.1 hp.2) I.small₁ I.small₂
  exact ⟨p,⟨le_max_left _ _,le_max_right _ _⟩,he⟩

theorem nearRim_center (z : Rim k q) : rim z ∈ I.nearRim := by
  have hr := I.pos.trans_le I.small₁
  let b : quadrant A.rounding.radius :=
    ⟨(0,0),⟨by simpa using hr,by simpa using hr⟩,le_rfl,le_rfl⟩
  refine ⟨(z,⟨b.val,b.property.1,Or.inr b.property.2.2⟩),?_,?_⟩
  · exact ⟨by simpa [b] using I.pos,by simpa [b] using I.pos⟩
  · exact (A.rounding.blockChart (z,b)).symm.trans
      ((congrArg A.block (A.rounding.center (z,b) rfl)).trans
        ((A.meet _ _).mpr ⟨rim z,rfl,rfl⟩).symm)

lemma remaining_interior {z} (hz : z ∉ I.nearRim) : ‖z.2.val‖ < 1 :=
  lt_of_le_of_ne z.2.property (fun h => hz (I.nearRim_center (z.1,⟨z.2.val,h⟩)))

lemma remaining_compact : IsCompact I.nearRimᶜ := by
  let : CompactSpace (HandleData.Sphere k) := Surgery.Radial.sphereCompact
  let : CompactSpace (Disk q) := Surgery.Radial.ballCompact
  exact I.nearRim_open.isClosed_compl.isCompact

/-- An update over U leaves the map on the old manifold unchanged and
retains every previously matched germ. -/
def Repair (U : Set (Wall k q)) : Prop :=
  ∀ J : Identification A B, J.old = I.old →
    ∃ K : Identification A B, K.old = I.old ∧ (∀ z, J.Good z → K.Good z) ∧ ∀ z ∈ U, K.Good z

lemma repair_all (hl : ∀ z : Wall k q, ‖z.2.val‖ < 1 → ∃ U ∈ 𝓝 z, I.Repair U) :
    ∃ J : Identification A B, J.old = I.old ∧ ∀ z, J.Good z := by
  have h : I.Repair I.nearRimᶜ := by
    apply I.remaining_compact.induction_on (p := I.Repair)
    · exact fun J hJ => ⟨J,hJ,fun _ h => h,fun _ h => h.elim⟩
    · intro s t h ht J hJ
      obtain ⟨K,hK,h₁,h₂⟩ := ht J hJ
      exact ⟨K,hK,h₁,fun z hz => h₂ z (h hz)⟩
    · intro s t hs ht J hJ
      obtain ⟨K,hK,h₁,h₂⟩ := hs J hJ
      obtain ⟨L,hL,h₃,h₄⟩ := ht K hK
      exact ⟨L,hL,fun z hz => h₃ z (h₁ z hz),
        fun z hz => hz.elim (fun h => h₃ z (h₂ z h)) (h₄ z)⟩
    · intro z hz
      obtain ⟨U,hU,h⟩ := hl z (I.remaining_interior hz)
      exact ⟨U,mem_nhdsWithin_of_mem_nhds hU,h⟩
  obtain ⟨J,hJ,h₁,h₂⟩ := h I rfl
  refine ⟨J,hJ,fun z => ?_⟩
  by_cases hz : z ∈ I.nearRim
  · exact h₁ z (I.nearRim_good hz)
  exact h₂ z hz
end Identification


/-- Glue product identifications on the old manifold and handle at the
sharp rim. No transition between the rounded graphs is required here. -/
theorem identifyPieces (A : Attachment W Y a) (B : Attachment W Z a)
    (F : W.X ≃ₜ W.X) (G : Handle k q ≃ₜ Handle k q)
    (hf : Preserves (charts W.smooth) (charts W.smooth) F)
    (hg : Preserves (handlePlots k q) (handlePlots k q) G)
    (ρ : Wall k q ≃ Wall k q)
    (hF : ∀ z, F (a z) = a (ρ z)) (hG : ∀ z, G (wall z) = wall (ρ z))
    (r : ℝ) (hr : 0 < r) (hr₁ : r ≤ A.rounding.radius) (hr₂ : r ≤ B.rounding.radius)
    (hl : ∀ z (p : leftHalf A.rounding.radius) (q : leftHalf B.rounding.radius),
      p.val ∈ square r → p.val = q.val → F (A.rounding.left (z,p)) = B.rounding.left (z,q))
    (hb : ∀ z (p : quadrant A.rounding.radius) (q : quadrant B.rounding.radius),
      p.val ∈ square r → p.val = q.val → G (A.rounding.right (z,p)) = B.rounding.right (z,q)) :
    ∃ I : Identification A B, I.old = F ∧ I.block = G := by
  obtain ⟨e,ho,ha⟩ := quotientComparison A.toPushout B.toPushout F G ρ hF hG
  refine ⟨⟨F,G,hf,hg,e,ho,ha,r,hr,hr₁,hr₂,?_⟩,rfl,rfl⟩
  intro z p q hp he
  by_cases h : 0 ≤ p.val.1
  · let l : leftHalf A.rounding.radius := ⟨p.val,p.property.1,h⟩
    let j : leftHalf B.rounding.radius := ⟨q.val,q.property.1,by rwa [← he]⟩
    exact (congrArg e (A.rounding.oldChart (z,l)).symm).trans ((ho _).trans
      ((congrArg B.old (hl z l j hp he)).trans (B.rounding.oldChart (z,j))))
  · have hu : p.val.1 ≤ 0 ∧ 0 ≤ p.val.2 := ⟨le_of_not_ge h,p.property.2.resolve_left h⟩
    let l : quadrant A.rounding.radius := ⟨p.val,p.property.1,hu⟩
    let j : quadrant B.rounding.radius := ⟨q.val,q.property.1,by rwa [← he]⟩
    exact (congrArg e (A.rounding.blockChart (z,l)).symm).trans ((ha _).trans
      ((congrArg B.block (hb z l j hp he)).trans (B.rounding.blockChart (z,j))))

variable {d : ℕ} {A M P₁ P₂ : Closed.{u} d}
  {D : Cobordism A M} {E₁ : Cobordism A P₁} {E₂ : Cobordism A P₂}
  {N : Framing M k q}
  (T₁ : Step D.outgoing E₁.outgoing N) (T₂ : Step D.outgoing E₂.outgoing N)

theorem compareLocal
    (h₁ : T₁.glue.old ∘ D.incoming.map = E₁.incoming.map)
    (h₂ : T₂.glue.old ∘ D.incoming.map = E₂.incoming.map)
    (I : Identification T₁.glue T₂.glue)
    (hi : ∀ x, ⇑I.old =ᶠ[𝓝 (D.incoming.map x)] id)
    (hl : ∀ z : Wall k q, ‖z.2.val‖ < 1 → ∃ U ∈ 𝓝 z, I.Repair U) :
    ∃ H : E₁.W.X → E₂.W.X,
      IsDiffeomorphism E₁.W.smooth E₂.W.smooth H ∧
      H '' range E₁.outgoing.map = range E₂.outgoing.map ∧
      (∀ y, H y ∈ boundary E₂.W.smooth ↔ y ∈ boundary E₁.W.smooth) ∧
      ∀ x, H ∘ T₁.glue.old =ᶠ[𝓝 (D.incoming.map x)] T₂.glue.old := by
  obtain ⟨J,hJ,h⟩ := I.repair_all hl
  have hp := sharp_preserves T₁.glue T₂.glue D.compact J.old J.block J.oldSmooth J.blockSmooth
    J.e J.onOld J.onBlock h
  apply compareFromSharp T₁ T₂ h₁ h₂ J.e _ hp J.radius J.pos J.small₁ J.small₂ J.align
  intro x
  filter_upwards [hi x] with y hy
  change J.e (T₁.glue.old y) = _
  rw [J.onOld,hJ,hy]
  rfl

end JointTopology.Cancellation.StepCompare


namespace JointTopology.Cancellation.StepCompare
open HandleData SurgeryData Set Filter Topology Surgery.Remark
universe u
variable {n k q : ℕ} {W Y Z : Body.{u} n} {a : Wall k q → W.X}
  {P : Pushout W Y a} {Q : Pushout W Z a}
  (R : Rounding P)

lemma wall_no_interior (z : Wall k q) : range (@wall k q) ∉ 𝓝 (wall z) := by
  intro hu
  let f : unitInterval → Handle k q := fun t =>
    (⟨t.val • z.1.val,by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1,
      z.1.property,mul_one]; exact t.property.2⟩,z.2)
  have hc : Continuous f := by unfold f; fun_prop
  have he : f 1 = wall z := by
    refine Prod.ext ?_ rfl
    exact Subtype.ext (one_smul ℝ _)
  let g : ℝ → unitInterval := fun t => if h : t ∈ Icc (0:ℝ) 1 then ⟨t,h⟩ else 1
  have hg : Tendsto g (𝓝[<] (1:ℝ)) (𝓝 1) := by
    apply tendsto_subtype_rng.mpr
    change Tendsto _ _ (𝓝 (1 : ℝ))
    apply Tendsto.congr' _ (tendsto_id.mono_left nhdsWithin_le_nhds)
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
    simp [g,ht.1.le,ht.2.le]
  obtain ⟨t,ht,b,hb⟩ := ((show ∀ᶠ t in 𝓝[<] (1:ℝ), t ∈ Ioo 0 1 from
    Ioo_mem_nhdsLT zero_lt_one).and ((hc.continuousAt.tendsto.comp hg).eventually
      (show ∀ᶠ p in 𝓝 (f 1), p ∈ range wall by rw [he]; exact hu))).exists
  have hn : ‖(g t).val • z.1.val‖ = 1 := by
    have eq : b.1.val = (g t).val • z.1.val := congrArg (fun p : Handle k q => p.1.val) hb
    rw [← eq,b.1.property]
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (g t).property.1,z.1.property,mul_one] at hn
  exact ht.2.ne (by simpa [g,ht.1.le,ht.2.le] using hn)

lemma wall_no_old (z : Wall k q) : range P.old ∉ 𝓝 (P.block (wall z)) := by
  intro h
  apply wall_no_interior z
  filter_upwards [P.blockEmb.continuous.continuousAt.preimage_mem_nhds h] with b hb
  obtain ⟨x,hx⟩ := hb
  obtain ⟨u,_,hu⟩ := (P.meet x b).mp hx
  exact ⟨u,hu⟩

/-- A point in the sharp patch on the wall cannot have negative second
coordinate. Otherwise its whole neighborhood belongs to the old summand. -/
lemma sharp_wall (p : Patch R) :
    sharp R p ∈ range (P.block ∘ wall) ↔ p.2.val.1 = 0 ∧ 0 ≤ p.2.val.2 := by
  constructor
  · rintro ⟨z,hz⟩
    have hv : 0 ≤ p.2.val.2 := by
      by_contra! hn
      have ho : IsOpen {b : Patch R | b.2.val.2 < 0} :=
        isOpen_lt (show Continuous (fun b : Patch R => b.2.val.2) by fun_prop) continuous_const
      apply wall_no_old (P := P) z
      change P.block (wall z) = _ at hz
      rw [hz]
      filter_upwards [((sharp_open R).isOpenMap _ ho).mem_nhds ⟨p,hn,rfl⟩] with y hy
      obtain ⟨b,hb,rfl⟩ := hy
      exact (inSector R b).1 (b.2.property.2.resolve_right (not_le.mpr hb))
    have hu : p.2.val.1 ≤ 0 := by
      by_contra! hn
      have ho : IsOpen {b : Patch R | 0 < b.2.val.1} :=
        isOpen_lt continuous_const (show Continuous (fun b : Patch R => b.2.val.1) by fun_prop)
      apply wall_no_old (P := P) z
      change P.block (wall z) = _ at hz
      rw [hz]
      filter_upwards [((sharp_open R).isOpenMap _ ho).mem_nhds ⟨p,hn,rfl⟩] with y hy
      obtain ⟨b,hb,rfl⟩ := hy
      exact (inSector R b).1 (le_of_lt hb)
    let b : Rim k q × quadrant R.radius := (p.1,⟨p.2.val,p.2.property.1,hu,hv⟩)
    exact ⟨(R.rightWall b).mp ⟨z,P.blockEmb.injective (hz.trans (R.blockChart b).symm)⟩,hv⟩
  · rintro ⟨hu,hv⟩
    let b : Rim k q × quadrant R.radius := (p.1,⟨p.2.val,p.2.property.1,hu.le,hv⟩)
    obtain ⟨z,hz⟩ := (R.rightWall b).mpr hu
    exact ⟨z,(congrArg P.block hz).trans (R.blockChart b)⟩

lemma sharp_wall_interior {z : Wall k q} (hz : ‖z.2.val‖ < 1)
    (p : Patch R) (h : P.block (wall z) = sharp R p) :
    p.2.val.1 = 0 ∧ 0 < p.2.val.2 := by
  obtain ⟨hu,hv⟩ := (sharp_wall R p).mp ⟨z,h⟩
  let b : Rim k q × quadrant R.radius := (p.1,⟨p.2.val,p.2.property.1,hu.le,hv⟩)
  refine ⟨hu,hv.lt_of_ne fun he => ?_⟩
  have hw := (R.rightFree b).mpr he.symm
  rw [← P.blockEmb.injective (h.trans (R.blockChart b).symm)] at hw
  exact hz.ne hw


lemma outsideInner {m} {B : Set (SmoothManifolds.ModelData.Euclidean m)}
    {f : B → Y.X} {x : B} (hy : f x ∉ inner R R.support) :
    sectorPlots R id B f x ↔ charts Y.smooth B f x := by
  by_cases h : f x ∈ range (sharp R)
  swap
  · exact outside_test R h rfl
  have hc (g : B → Patch R) (hg : ContinuousAt g x) (he : sharp R ∘ g =ᶠ[𝓝 x] f) :
      ambient (readPatch R id) B g x ↔ charts Y.smooth B f x := by
    let j := (Homeomorph.refl (Rim k q)).prodCongr R.change
    have ho : IsClosed {p : Patch R | |p.2.val.1| ≤ R.support ∧ |p.2.val.2| ≤ R.support} :=
      (isClosed_le (show Continuous (fun p : Patch R => |p.2.val.1|) by fun_prop)
        (continuous_const (y := R.support))).inter
      (isClosed_le (show Continuous (fun p : Patch R => |p.2.val.2|) by fun_prop)
        (continuous_const (y := R.support)))
    have hx : ¬ (|(g x).2.val.1| ≤ R.support ∧ |(g x).2.val.2| ≤ R.support) := fun a =>
      hy ⟨g x,a,he.eq_of_nhds⟩
    have eq : readPatch R id ∘ g =ᶠ[𝓝 x]
        (fun p : Rim k q × R.domain => (p.1.1.val,p.1.2.val,p.2.val)) ∘ j ∘ g := by
      filter_upwards [hg.preimage_mem_nhds (ho.isOpen_compl.mem_nhds hx)] with y hy'
      have he' := R.fixed (g y).2 (fun a => hy' ⟨a.1.le,a.2.le⟩)
      exact congrArg (fun u => ((g y).1.1.val,(g y).1.2.val,u)) he'.symm
    have ht := R.product.2 _ m B (j ∘ g) x rfl
    constructor
    · rintro ⟨U,hU,hx,G,hG,hg'⟩
      exact CollarComparison.charts_congr (ht.mp ⟨U,hU,hx,G,hG,hg'.trans eq⟩) he
    · intro hf
      obtain ⟨U,hU,hx,G,hG,hg'⟩ := ht.mpr (CollarComparison.charts_congr hf he.symm)
      exact ⟨U,hU,hx,G,hG,hg'.trans eq.symm⟩
  constructor
  · intro hf
    obtain ⟨g,hg,he,ha⟩ := hf.2 h
    exact (hc g hg he).mp ha
  intro hf
  obtain ⟨g,hg,he⟩ := patchLift R hf.1 h
  exact ⟨fun hn => (hn h).elim,fun _ => ⟨g,hg,he,(hc g hg he).mpr hf⟩⟩


open Surgery.TraceCharts Surgery.TraceCharts.Prepared

/-- Signed coordinates on an interior wall patch in the sharp structure. -/
structure Signed (A : Attachment W Y a) (z : Wall k q)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  U : Set (E × ℝ)
  opened : IsOpen U
  j : U → Y.X
  chart : openProduct (ambient Subtype.val) (sectorPlots A.rounding id) j
  mem : A.block (wall z) ∈ range j
  old : ∀ p, j p ∈ range A.old ↔ 0 ≤ p.val.2
  block : ∀ p, j p ∈ range A.block ↔ p.val.2 ≤ 0

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X]

lemma signedOfChart (A : Attachment W Y a) (z : Wall k q)
    (j : X → Y.X) (hj : IsOpenEmbedding j) (p : X) (hp : j p = A.block (wall z))
    (c : OpenPartialHomeomorph X (E × ℝ)) (hc : p ∈ c.source)
    (test : ∀ {m} {B : Set (SmoothManifolds.ModelData.Euclidean m)}
      (f : B → X) (x : B), ContinuousAt f x → f x ∈ c.source →
      (sectorPlots A.rounding id B (j ∘ f) x ↔ Good x (c ∘ f)))
    (old : ∀ b ∈ c.source, j b ∈ range A.old ↔ 0 ≤ (c b).2)
    (block : ∀ b ∈ c.source, j b ∈ range A.block ↔ (c b).2 ≤ 0) :
    Nonempty (Signed A z E) := by
  let f : c.target → X := fun x => c.symm x.val
  have hf : IsOpenEmbedding f := c.symm.isOpenEmbedding_restrict
  have he (x : c.target) : c (f x) = x.val := c.right_inv x.property
  have hm (x : c.target) : f x ∈ c.source := c.map_target x.property
  refine ⟨⟨c.target,c.open_target,j ∘ f,⟨hj.comp hf,?_⟩,?_,?_,?_⟩⟩
  · intro _ m B g x _
    have eq : c ∘ f ∘ g = Subtype.val ∘ g := funext fun y => he _
    have h (hg : ContinuousAt g x) := test (f ∘ g) x (hf.continuous.continuousAt.comp hg) (hm _)
    constructor
    · intro hg
      have cg : ContinuousAt g x := IsInducing.subtypeVal.continuousAt_iff.mpr
        (germContinuous (show Good x (Subtype.val ∘ g) from hg))
      exact (h cg).mpr (by rw [eq]; exact hg)
    · intro hg
      have cg : ContinuousAt g x := (hj.comp hf).isEmbedding.continuousAt_iff.mpr
        ((sector_local _ _).cont hg)
      have hv := (h cg).mp hg
      rw [eq] at hv
      exact hv
  · exact ⟨⟨c p,c.map_source hc⟩,(congrArg j (c.left_inv hc)).trans hp⟩
  · intro x
    exact (old _ (hm x)).trans (by rw [he])
  · intro x
    exact (block _ (hm x)).trans (by rw [he])



lemma angleCoord (r : ℝ) [Nonempty (angle r)] :
    ∃ c : OpenPartialHomeomorph (angle r) Plane, (∀ b, c b = b.val.swap) ∧
      ∀ b, b ∈ c.source ↔ 0 < b.val.2 := by
  let U := {p : angle r | 0 < p.val.2}
  have ho : IsOpen U := isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val)
  have he : IsOpenEmbedding (U.domRestrict (Subtype.val : angle r → Plane)) := by
    refine ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal,?_⟩
    rw [Set.range_domRestrict,show Subtype.val '' U = square r ∩ {p : Plane | 0 < p.2} from ?_]
    · have hs : IsOpen (square r) :=
        (isOpen_lt continuous_fst.abs (continuous_const (y := r))).inter
          (isOpen_lt continuous_snd.abs (continuous_const (y := r)))
      exact hs.inter (isOpen_lt continuous_const continuous_snd)
    ext p
    exact ⟨by rintro ⟨b,hb,rfl⟩; exact ⟨b.property.1,hb⟩,
      fun h => ⟨⟨p,h.1,.inr (le_of_lt h.2)⟩,h.2,rfl⟩⟩
  let c := OpenPartialHomeomorph.ofContinuousOpenRestrict
    (Subtype.val_injective.injOn.toPartialEquiv Subtype.val U)
    continuous_subtype_val.continuousOn he.isOpenMap ho
  exact ⟨c.trans (Homeomorph.prodComm ℝ ℝ).toOpenPartialHomeomorph,fun b => rfl,
    fun b => ⟨fun h => h.1, fun h => ⟨h,mem_univ _⟩⟩⟩

lemma sharp_sides (p : Patch R) (hv : 0 < p.2.val.2) :
    (sharp R p ∈ range P.old ↔ 0 ≤ p.2.val.1) ∧
    (sharp R p ∈ range P.block ↔ p.2.val.1 ≤ 0) := by
  have both (ho : sharp R p ∈ range P.old) (hb : sharp R p ∈ range P.block) :
      p.2.val.1 = 0 := by
    obtain ⟨x,hx⟩ := ho
    obtain ⟨b,hb⟩ := hb
    obtain ⟨z,_,rfl⟩ := (P.meet x b).mp (hx.trans hb.symm)
    exact ((sharp_wall R p).mp ⟨z,hb⟩).1
  refine ⟨⟨fun ho => ?_,(inSector R p).1⟩,⟨fun hb => ?_,fun h => (inSector R p).2 h hv.le⟩⟩
  · exact le_of_not_gt fun h => h.ne (both ho ((inSector R p).2 h.le hv.le))
  · exact le_of_not_gt fun h => h.ne' (both ((inSector R p).1 h.le) hb)

abbrev RimBase (k q : ℕ) := (V (k-1) × V (q-1)) × ℝ

theorem signedAtRimChart (A : Attachment W Y a) (z : Wall k q)
    (hz : ‖z.2.val‖ < 1) (p : Patch A.rounding)
    (hp : A.block (wall z) = sharp A.rounding p) : Nonempty (Signed A z (RimBase k q)) := by
  obtain ⟨_,hv⟩ := sharp_wall_interior A.rounding hz p hp
  obtain ⟨c,hc,tc⟩ := sphereCoord p.1.1
  obtain ⟨b,hb,tb⟩ := sphereCoord p.1.2
  let : Nonempty (angle A.rounding.radius) := ⟨p.2⟩
  obtain ⟨d,hd,sd⟩ := angleCoord A.rounding.radius
  let w := ((c.prod b).prod d).trans
    (Homeomorph.prodAssoc (V (k-1) × V (q-1)) ℝ ℝ).symm.toOpenPartialHomeomorph
  have hw : p ∈ w.source := ⟨⟨⟨hc,hb⟩,(sd _).mpr hv⟩,mem_univ _⟩
  apply signedOfChart A z (sharp A.rounding) (sharp_open A.rounding) p hp.symm w hw
  · intro m B f x hf hx
    apply (sharp_test A.rounding _ m B f x rfl).symm.trans
    change Good x (fun y => ((f y).1.1.val,(f y).1.2.val,(f y).2.val)) ↔
      Good x (fun y => (((c (f y).1.1,b (f y).1.2),(d (f y).2).1),(d (f y).2).2))
    simp only [hd,Prod.fst_swap,Prod.snd_swap,goodPair]
    rw [tc (fun y => (f y).1.1) x hf.fst.fst hx.1.1.1,
      tb (fun y => (f y).1.2) x hf.fst.snd hx.1.1.2]
    tauto
  · intro y hy
    change _ ↔ 0 ≤ (d y.2).2
    rw [hd]
    exact (sharp_sides A.rounding y ((sd _).mp hy.1.2)).1
  · intro y hy
    change _ ↔ (d y.2).2 ≤ 0
    rw [hd]
    exact (sharp_sides A.rounding y ((sd _).mp hy.1.2)).2


abbrev WallBase (k q : ℕ) := V (k-1) × V q

theorem signedAway (A : Attachment W Y a) (z : Wall k q)
    (hy : A.block (wall z) ∉ range (sharp A.rounding)) :
    Nonempty (Signed A z (WallBase k q)) := by
  let : CompactSpace (HandleData.Sphere k) := Surgery.Radial.sphereCompact
  let : CompactSpace (Disk q) := Surgery.Radial.ballCompact
  let : T2Space Y.X := Y.smooth.topologicalManifold.hausdorff
  have eq (u) : A.old (a u) = A.block (wall u) := (A.meet _ _).mpr ⟨u,rfl,rfl⟩
  obtain ⟨U,r,ho,hz,hr,hu,j,l,b,hj,_,_,hb,hs⟩ :=
    A.glue z (by rw [eq]; exact off_zone _ hy)
  let t : Ioo (-r) r := ⟨0,neg_lt_zero.mpr hr,hr⟩
  let p : Band U r := (⟨z,hz⟩,t)
  have hj₀ (u : U) : j (u,t) = A.old (a u.val) := by
    let v : U × Ico (0:ℝ) r := (u,⟨0,le_rfl,hr⟩)
    exact (hs v t rfl).1.trans (congrArg A.old (hb v rfl).1)
  have hp : j p = A.block (wall z) := (hj₀ p.1).trans (eq z)
  let K := (A.old ∘ a) '' Uᶜ ∪ inner A.rounding A.rounding.support
  have hk : IsClosed K :=
    ((ho.isClosed_compl.isCompact.image
      (A.oldEmb.continuous.comp A.foot.2.2.1.continuous)).isClosed).union
        (inner_closed A.rounding A.rounding.small)
  have hnot : j p ∉ K := by
    rintro (⟨y,hY,hey⟩|h)
    · have he : y = z := A.foot.2.2.1.injective (A.oldEmb.injective (hey.trans (hj₀ p.1)))
      exact hY (he.symm ▸ hz)
    · apply hy
      rw [← hp,sharp_range]
      exact inner_subset _ _ h
  let : Nonempty U := ⟨p.1⟩
  let : Nonempty (Ioo (-r) r) := ⟨t⟩
  obtain ⟨c,hc,tc⟩ := sphereCoord p.1.val.1
  obtain ⟨d,hd,sd⟩ := diskCoord q
  let i := ho.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
  let v := (isOpen_Ioo (a := -r) (b := r)).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
  let w := ((i.trans (c.prod d)).prod v).restrOpen (j ⁻¹' Kᶜ)
    (hk.isOpen_compl.preimage hj.1.continuous)
  have hw : p ∈ w.source :=
    ⟨⟨⟨mem_univ _,hc,(sd _).mpr (hu hz)⟩,mem_univ _⟩,hnot⟩
  have plus (u : Band U r) (h : 0 ≤ u.2.val) : j u ∈ range A.old :=
    ⟨_,(hs (u.1,⟨u.2.val,h,u.2.property.2⟩) u.2 rfl).1.symm⟩
  have minus (u : Band U r) (h : u.2.val ≤ 0) : j u ∈ range A.block := by
    let y : U × Ico (0:ℝ) r := (u.1,⟨-u.2.val,neg_nonneg.mpr h,by linarith [u.2.property.1]⟩)
    let y' : Ioo (-r) r := ⟨-u.2.val,by linarith [u.2.property.2],y.2.property.2⟩
    exact ⟨_,((hs y y' rfl).2 u.2 (neg_neg _).symm).symm⟩
  have both (u : Band U r) (hx : u ∈ w.source) (h₁ : j u ∈ range A.old)
      (h₂ : j u ∈ range A.block) : u.2.val = 0 := by
    obtain ⟨x,hx'⟩ := h₁
    obtain ⟨y,hy'⟩ := h₂
    obtain ⟨z,hz,_⟩ := (A.meet x y).mp (hx'.trans hy'.symm)
    have he := (congrArg A.old hz).trans hx'
    have hz' : z ∈ U := by
      by_contra hn
      exact hx.2 (.inl ⟨z,hn,he⟩)
    exact congrArg (fun a : Band U r => a.2.val)
      (hj.1.injective (he.symm.trans (hj₀ ⟨z,hz'⟩).symm))
  apply signedOfChart A z j hj.1 p hp w hw
  · intro m B f x hf hx
    have hn : j (f x) ∉ inner A.rounding A.rounding.support := fun h => hx.2 (.inr h)
    refine (outsideInner A.rounding (f := j ∘ f) hn).trans
      ((hj.2 _ _ _ f x rfl).symm.trans ?_)
    change Good x (fun y => ((f y).1.val.1.val,(f y).1.val.2.val,(f y).2.val)) ↔
      Good x (fun y => ((c (f y).1.val.1,d (f y).1.val.2),(f y).2.val))
    simp only [hd,goodPair]
    rw [tc (fun y => (f y).1.val.1) x (continuous_subtype_val.continuousAt.comp hf.fst).fst
      hx.1.1.2.1]
    tauto
  · intro u hx
    change j u ∈ range A.old ↔ 0 ≤ u.2.val
    exact ⟨fun h => le_of_not_gt fun hh => hh.ne (both u hx h (minus u hh.le)),plus _⟩
  · intro u hx
    change j u ∈ range A.block ↔ u.2.val ≤ 0
    exact ⟨fun h => le_of_not_gt fun hh => hh.ne' (both u hx (plus u hh.le) h),minus _⟩


/-- Intrinsic Euclidean signed charts without any restriction on the size
of the original rounding zone. -/
theorem signedChart (A : Attachment W Y a) (z : Wall k q) (hz : ‖z.2.val‖ < 1) :
    Nonempty (Signed A z (WallBase k q)) ∨ Nonempty (Signed A z (RimBase k q)) := by
  by_cases hy : A.block (wall z) ∈ range (sharp A.rounding)
  · obtain ⟨p,hp⟩ := hy
    exact Or.inr (signedAtRimChart A z hz p hp.symm)
  exact Or.inl (signedAway A z hy)

lemma band_summands (A : Attachment W Y a) (z : Wall k q)
    (hy : A.block (wall z) ∉ range (sharp A.rounding)) :
    matchesAt (charts W.smooth) (sectorPlots A.rounding id) A.old (a z) ∧
    matchesAt (handlePlots k q) (sectorPlots A.rounding id) A.block (wall z) := by
  have eq : A.old (a z) = A.block (wall z) := (A.meet _ _).mpr ⟨z,rfl,rfl⟩
  obtain ⟨U,r,ho,hz,hr,hu,j,l,b,hj,hl,hb,base,hs⟩ :=
    A.glue z (by rw [eq]; exact off_zone _ hy)
  let p : U × Ico (0:ℝ) r := (⟨z,hz⟩,⟨0,le_rfl,hr⟩)
  let plus : U × Ico (0:ℝ) r → Band U r := fun x =>
    (x.1,⟨x.2.val,lt_of_lt_of_le (neg_lt_zero.mpr hr) x.2.property.1,x.2.property.2⟩)
  let minus : U × Ico (0:ℝ) r → Band U r := fun x =>
    (x.1,⟨-x.2.val,neg_lt_neg x.2.property.2,(neg_nonpos.mpr x.2.property.1).trans_lt hr⟩)
  have he₁ : A.old ∘ l = j ∘ plus :=
    funext fun x => ((hs x (plus x).2 rfl).1).symm
  have he₂ : A.block ∘ b = j ∘ minus :=
    funext fun x => ((hs x (plus x).2 rfl).2 (minus x).2 rfl).symm
  have hn : A.block (wall z) ∉ inner A.rounding A.rounding.support := by
    rw [sharp_range] at hy
    exact fun h => hy (inner_subset _ _ h)
  have el : l p = a z := (base p rfl).1
  have eb : b p = wall z := (base p rfl).2
  constructor
  · rw [← el]
    apply transferTest (chart_local W) (sector_local _ _) A.oldEmb hl.1.injective
      (hl.1.isOpen_range.mem_nhds ⟨p,rfl⟩) (hl.2 p)
    intro m B f x hx
    have hout : (A.old ∘ l ∘ f) x ∉ inner A.rounding A.rounding.support := by
      simpa only [Function.comp_apply,hx,el,eq] using hn
    refine Iff.trans ?_ (outsideInner _ hout).symm
    rw [← Function.comp_assoc,he₁]
    exact hj.2 _ m B (plus ∘ f) x rfl
  · rw [← eb]
    apply transferTest (handle_local _ _) (sector_local _ _) A.blockEmb hb.1.injective
      (hb.1.isOpen_range.mem_nhds ⟨p,rfl⟩) (hb.2 p)
    intro m B f x hx
    have hout : (A.block ∘ b ∘ f) x ∉ inner A.rounding A.rounding.support := by
      simpa only [Function.comp_apply,hx,eb] using hn
    refine Iff.trans ?_ (outsideInner _ hout).symm
    rw [← Function.comp_assoc,he₂]
    refine Iff.trans ?_ (hj.2 _ m B (minus ∘ f) x rfl)
    change Good x (fun y => ((f y).1.val.1.val,(f y).1.val.2.val,(f y).2.val)) ↔
      Good x (fun y => ((f y).1.val.1.val,(f y).1.val.2.val,-(f y).2.val))
    simp only [goodPair]
    refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
    constructor
    · exact fun h => germMap h (fun t => -t) contDiff_neg
    · intro h
      simpa only [neg_neg] using germMap h (fun t => -t) contDiff_neg

lemma wall_summands (A : Attachment W Y a) (z : Wall k q) :
    matchesAt (charts W.smooth) (sectorPlots A.rounding id) A.old (a z) ∧
    matchesAt (handlePlots k q) (sectorPlots A.rounding id) A.block (wall z) := by
  by_cases hy : A.block (wall z) ∈ range (sharp A.rounding)
  swap
  · exact band_summands A z hy
  obtain ⟨p,hp⟩ := hy
  obtain ⟨hu,hv⟩ := (sharp_wall A.rounding p).mp ⟨z,hp.symm⟩
  let l : Rim k q × leftHalf A.rounding.radius := (p.1,⟨p.2.val,p.2.property.1,hu.ge⟩)
  let b : Rim k q × quadrant A.rounding.radius := (p.1,⟨p.2.val,p.2.property.1,hu.le,hv⟩)
  have eq : A.old (a z) = A.block (wall z) := (A.meet _ _).mpr ⟨z,rfl,rfl⟩
  have el : A.rounding.left l = a z :=
    A.oldEmb.injective ((A.rounding.oldChart l).trans (hp.trans eq.symm))
  have eb : A.rounding.right b = wall z := A.blockEmb.injective ((A.rounding.blockChart b).trans hp)
  rw [← el,← eb]
  exact ⟨side_test A.rounding (chart_local W) A.oldEmb A.rounding.leftProduct
      (fun _ h => ⟨h.1,.inl h.2⟩) A.rounding.oldChart l,
    side_test A.rounding (handle_local k q) A.blockEmb A.rounding.rightProduct
      (fun _ h => ⟨h.1,.inr h.2.2⟩) A.rounding.blockChart b⟩

theorem old_preserves (A : Attachment W Y a) :
    Preserves (charts W.smooth) (sectorPlots A.rounding id) A.old := by
  intro x
  by_cases h : x ∈ range a
  · obtain ⟨z,rfl⟩ := h
    exact (wall_summands A z).1
  exact sharp_old A x h

theorem block_preserves (A : Attachment W Y a) :
    Preserves (handlePlots k q) (sectorPlots A.rounding id) A.block := by
  intro x
  by_cases h : x ∈ range wall
  · obtain ⟨z,rfl⟩ := h
    exact (wall_summands A z).2
  exact sharp_block A x h

end JointTopology.Cancellation.StepCompare
namespace JointTopology.Cancellation.StepCompare.WallChange
open Set Filter Topology
open scoped ContDiff
set_option maxHeartbeats 600000
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma ray {x : E × ℝ} (v : E × ℝ) :
    HasDerivAt (fun r : ℝ => x + r • v) v 0 := by
  simpa using! (((hasDerivAt_id (0:ℝ)).smul_const v).const_add x)

lemma inward {f : E × ℝ → F × ℝ} {x : E × ℝ} {L : E × ℝ →L[ℝ] F × ℝ}
    (h : HasFDerivAt f L x) (hx : (f x).2 = 0) (v : E × ℝ)
    (hs : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 ≤ (f (x + r • v)).2) :
    0 ≤ (L v).2 := by
  have hd : HasDerivAt (fun r : ℝ => (f (x + r • v)).2) (L v).2 0 := by
    have h1 := (show HasFDerivAt f L (x + (0:ℝ) • v) by simpa using h).snd.comp_hasDerivAt 0 (ray (x := x) v)
    exact h1
  have ht := hasDerivWithinAt_iff_tendsto_slope.mp (hd.hasDerivWithinAt (s := Ici 0))
  rw [Ici_sdiff_left] at ht
  apply ge_of_tendsto ht
  filter_upwards [hs,self_mem_nhdsWithin] with r hr hr'
  simp only [slope_def_field,zero_smul,add_zero,hx,sub_zero]
  exact div_nonneg hr (le_of_lt hr')

lemma tangent {f : E × ℝ → E × ℝ} {x : E × ℝ} {L : E × ℝ →L[ℝ] E × ℝ}
    (h : HasFDerivAt f L x) (hx : x.2 = 0)
    (hf : ∀ᶠ y in 𝓝 x, y.2 = 0 → f y = y)
    (v : E × ℝ) (hv : v.2 = 0) : L v = v := by
  let l := fun r : ℝ => x + r • v
  have d : HasDerivAt l v 0 := ray v
  have e : l 0 = x := by simp [l]
  rw [← e] at h hf
  have eq : f ∘ l =ᶠ[𝓝 0] l := by
    filter_upwards [d.continuousAt.eventually hf] with r hr
    exact hr (by simp [l,hx,hv])
  exact ((h.comp_hasDerivAt 0 d).congr_of_eventuallyEq eq.symm).unique d

lemma interpolate {H : E × ℝ → E × ℝ} {x : E × ℝ} {L : E × ℝ →L[ℝ] E × ℝ}
    (h : HasFDerivAt H L x) (hx : x.2 = 0)
    (hf : ∀ᶠ y in 𝓝 x, y.2 = 0 → H y = y)
    (hi : Function.Injective L) (hn : ∀ v, 0 ≤ v.2 → 0 ≤ (L v).2)
    {χ : E × ℝ → ℝ} (hc : DifferentiableAt ℝ χ x) (hb : χ x ∈ Icc 0 1)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    Function.Injective (fderiv ℝ (fun y => y + t • χ y • (H y - y)) x) := by
  have d := (hasFDerivAt_id x).add ((hc.hasFDerivAt.smul (h.sub (hasFDerivAt_id x))).const_smul t)
  rw [show fderiv ℝ (fun y => y + t • χ y • (H y - y)) x = _ from d.fderiv]
  have e := hf.self_of_nhds hx
  let a := t * χ x
  have ha : 0 ≤ a := mul_nonneg ht.1 hb.1
  have hb' : a ≤ 1 := (mul_le_of_le_one_left hb.1 ht.2).trans hb.2
  have ker (v : E × ℝ) (hv : v + a • (L v - v) = 0) : v = 0 := by
    by_cases he : a = 1
    · rw [he,one_smul,add_sub_cancel] at hv
      exact hi (hv.trans (map_zero L).symm)
    have hv' := congrArg Prod.snd hv
    change v.2 + a * ((L v).2 - v.2) = 0 at hv'
    have hz : v.2 = 0 := by
      rcases lt_trichotomy v.2 0 with hl|hl|hl
      · have hn' := hn (-v) (by simpa using hl.le)
        simp only [map_neg,Prod.snd_neg,neg_nonneg] at hn'
        nlinarith [mul_nonpos_of_nonneg_of_nonpos ha hn',mul_neg_of_pos_of_neg
          (sub_pos.mpr (lt_of_le_of_ne hb' he)) hl]
      · exact hl
      · nlinarith [mul_nonneg ha (hn v hl.le),mul_pos (sub_pos.mpr (lt_of_le_of_ne hb' he)) hl]
    simpa [tangent h hx hf v hz] using hv
  intro u v huv
  apply sub_eq_zero.mp
  apply ker
  replace huv := sub_eq_zero.mpr huv
  rw [← map_sub] at huv
  simpa [e,a,mul_smul] using huv

lemma derivative_left {f : E × ℝ → F × ℝ} {g : F × ℝ → E × ℝ} {x : E × ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (f x))
    (hx : x.2 = 0) (s : Set ℝ) (hs : s = Ici 0 ∨ s = Iic 0)
    (h : ∀ᶠ y in 𝓝 x, y.2 ∈ s → g (f y) = y) :
    Function.Injective (fderiv ℝ f x) := by
  have d := hg.hasFDerivAt.comp x hf.hasFDerivAt
  have aux (v : E × ℝ) (hv : v.2 ∈ s) :
      fderiv ℝ g (f x) (fderiv ℝ f x v) = v := by
    let l := fun r : ℝ => x + r • v
    have dr : HasDerivAt l v 0 := ray v
    have e : l 0 = x := by simp [l]
    have d' := d
    have hh := h
    rw [← e] at d' hh
    have eq : (g ∘ f) ∘ l =ᶠ[𝓝[≥] 0] l := by
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds
        (dr.continuousAt.eventually hh),self_mem_nhdsWithin] with r hr hr'
      apply hr
      change x.2 + r * v.2 ∈ s
      rw [hx,zero_add]
      rcases hs with rfl|rfl
      · exact mul_nonneg (show 0 ≤ r from hr') (show 0 ≤ v.2 from hv)
      · exact mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ r from hr') (show v.2 ≤ 0 from hv)
    have dd := (((d'.comp_hasDerivAt 0 dr).hasDerivWithinAt).congr_of_eventuallyEq eq.symm
      (eq.symm.eq_of_nhdsWithin (by simp)))
    have de := (uniqueDiffWithinAt_Ici _).eq_deriv _ dd dr.hasDerivWithinAt
    rw [e] at de
    exact de
  apply Function.LeftInverse.injective (g := fderiv ℝ g (f x))
  intro v
  by_cases h' : v.2 ∈ s
  · exact aux v h'
  have hv : (-v).2 ∈ s := by
    rcases hs with rfl|rfl <;> simp at * <;> linarith
  simpa using aux (-v) hv

lemma negative_sign {f : E × ℝ → F × ℝ} {x : E × ℝ}
    (h : DifferentiableAt ℝ f x) (hx : x.2 = 0) (hy : (f x).2 = 0)
    (hs : ∀ᶠ y in 𝓝 x, y.2 ≤ 0 → (f y).2 ≤ 0)
    (v : E × ℝ) (hv : 0 ≤ v.2) : 0 ≤ (fderiv ℝ f x v).2 := by
  have a := inward h.hasFDerivAt.neg (by simp [hy]) (-v) (by
    have ht := (ray (x := x) (-v)).continuousAt
    have he : Tendsto (fun r : ℝ => x + r • -v) (𝓝 0) (𝓝 x) := by
      simpa using ht.tendsto
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (he.eventually hs),self_mem_nhdsWithin] with r hr hr'
    change -(f _).2 ≥ 0
    apply neg_nonneg.mpr
    apply hr
    change x.2 + r * -v.2 ≤ 0
    rw [hx,zero_add]
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hr') (neg_nonpos.mpr hv))
  simpa using a

lemma positive_sign {f : E × ℝ → F × ℝ} {x : E × ℝ}
    (h : DifferentiableAt ℝ f x) (hx : x.2 = 0) (hy : (f x).2 = 0)
    (hs : ∀ᶠ y in 𝓝 x, 0 ≤ y.2 → 0 ≤ (f y).2)
    (v : E × ℝ) (hv : 0 ≤ v.2) : 0 ≤ (fderiv ℝ f x v).2 := by
  apply inward h.hasFDerivAt hy
  have he : Tendsto (fun r : ℝ => x + r • v) (𝓝 0) (𝓝 x) := by
    simpa using (ray (x := x) v).continuousAt.tendsto
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
    (he.eventually hs),self_mem_nhdsWithin] with r hr hr'
  apply hr
  change 0 ≤ x.2 + r * v.2
  rw [hx,zero_add]
  exact mul_nonneg (le_of_lt hr') hv

variable [FiniteDimensional ℝ E]

lemma smoothExtend {K : Set E} (hk : IsClosed K) (f : E → F)
    (hl : ∀ x ∈ K, ∃ U ∈ 𝓝 x, ∃ g : E → F, ContDiffOn ℝ ∞ g U ∧ EqOn g f (U ∩ K)) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ EqOn g f K := by
  let t := fun x => {y : F | x ∈ K → y = f x}
  have ht (x) : Convex ℝ (t x) := by
    by_cases h : x ∈ K
    · simp [t,h,Set.ofPred_eq_eq_singleton]
    · simpa [t,h] using (convex_univ : Convex ℝ (Set.univ : Set F))
  have hl' (x : E) : ∃ U ∈ 𝓝 x, ∃ g : E → F, ContDiffOn ℝ ∞ g U ∧ ∀ y ∈ U, g y ∈ t y := by
    by_cases h : x ∈ K
    · obtain ⟨U,hu,g,hg,he⟩ := hl x h
      exact ⟨U,hu,g,hg,fun y hy hy' => he ⟨hy,hy'⟩⟩
    exact ⟨Kᶜ,hk.isOpen_compl.mem_nhds h,fun _ => 0,contDiffOn_const,
      fun y hy hy' => (hy hy').elim⟩
  obtain ⟨g,hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local
    (modelWithCornersSelf ℝ E) (n := ⊤) ht (by
      intro x
      simp_rw [contMDiffOn_iff_contDiffOn]
      exact hl' x)
  exact ⟨g,contMDiff_iff_contDiff.mp g.contMDiff,fun x hx => hg x hx⟩

lemma below (e : (E × ℝ) ≃ₜ (E × ℝ)) {C : Set (E × ℝ)}
    (hc : IsCompact C) (he : ∀ x ∉ C, e x = x) (hz : ∀ x, x.2 = 0 → e x = x)
    (x : E × ℝ) (hx : x.2 ≤ 0) : (e x).2 ≤ 0 := by
  obtain ⟨b,hb⟩ := (hc.image continuous_snd).bddBelow
  obtain ⟨a,ha⟩ := exists_lt (min b x.2)
  have hax := ha.trans_le (min_le_right _ _)
  have hfix : e (x.1,a) = (x.1,a) :=
    he _ (fun h => (ha.trans_le (min_le_left _ _)).not_ge (hb ⟨_,h,rfl⟩))
  by_contra! h
  have hcont : Continuous (fun r : ℝ => (e (x.1,r)).2) := by fun_prop
  obtain ⟨r,hr,heq⟩ := intermediate_value_Icc hax.le hcont.continuousOn
    (show (0:ℝ) ∈ Icc (e (x.1,a)).2 (e (x.1,x.2)).2 from
      ⟨by rw [hfix]; exact hax.le.trans hx,h.le⟩)
  change (e (x.1,r)).2 = 0 at heq
  have hh := e.injective (hz _ heq)
  have er : r = 0 := by rw [hh] at heq; exact heq
  have ex := le_antisymm hx (er ▸ hr.2 : 0 ≤ x.2)
  rw [hz x ex,ex] at h
  exact lt_irrefl _ h

structure Change (U : Set (E × ℝ)) where
  e : (E × ℝ) ≃ₜ (E × ℝ)
  smooth : ContDiff ℝ ∞ e
  inverse : ContDiff ℝ ∞ e.symm
  C : Set (E × ℝ)
  compact : IsCompact C
  sub : C ⊆ U
  fixed : ∀ x ∉ C, e x = x
  plane : ∀ x, x.2 = 0 → e x = x

lemma Change.side {U : Set (E × ℝ)} (c : Change U) (x) :
    (c.e x).2 ≤ 0 ↔ x.2 ≤ 0 := by
  refine ⟨fun h => ?_,below _ c.compact c.fixed c.plane _⟩
  simpa using below c.e.symm c.compact
    (fun y hy => c.e.symm_apply_eq.mpr (c.fixed y hy).symm)
    (fun y hy => c.e.symm_apply_eq.mpr (c.plane y hy).symm) _ h

theorem supported {U : Set (E × ℝ)} (hu : IsOpen U)
    {H : E × ℝ → E × ℝ} (hs : ContDiff ℝ ∞ H)
    {χ : E × ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (hb : range χ ⊆ Icc 0 1)
    (hk : HasCompactSupport χ) (hw : tsupport χ ⊆ U)
    (hf : ∀ x ∈ tsupport χ, x.2 = 0 → ∀ᶠ y in 𝓝 x, y.2 = 0 → H y = y)
    (hi : ∀ x ∈ tsupport χ, x.2 = 0 → Function.Injective (fderiv ℝ H x))
    (hn : ∀ x ∈ tsupport χ, x.2 = 0 → ∀ v, 0 ≤ v.2 → 0 ≤ (fderiv ℝ H x v).2) :
    ∃ c : Change U, ∀ x, x.2 = 0 →
      ⇑c.e =ᶠ[𝓝 x] fun y => y + χ y • (H y - y) := by
  let K := tsupport χ ∩ {x | x.2 = 0}
  let V := fun y => χ y • (H y - y)
  have hz (x : E × ℝ) (hx : x.2 = 0) : V x = 0 := by
    by_cases h : x ∈ tsupport χ
    · simp [V,(hf x h hx).self_of_nhds hx]
    simp [V,image_eq_zero_of_notMem_tsupport h]
  have hd (t : ℝ) (ht : t ∈ Icc 0 1) (x) (hx : x ∈ K) :
      Function.Injective (fderiv ℝ (fun y => y + t • V y) x) :=
    interpolate ((hs.differentiable (by simp)) x).hasFDerivAt hx.2
      (hf x hx.1 hx.2) (hi x hx.1 hx.2) (hn x hx.1 hx.2)
      ((hc.differentiable (by simp)) x) (hb (mem_range_self x)) ht
  have hK : IsCompact K := hk.inter_right (isClosed_eq continuous_snd continuous_const)
  obtain ⟨e,C,he,he',hC,hsub,heq,h0,hg⟩ := LocalExtension.extend hK hu
    (fun x hx => hw hx.1) (show ContDiff ℝ ∞ V from hc.smul (hs.sub contDiff_id))
    (fun x hx => hz x hx.2) hd
  refine ⟨⟨e,he,he',C,hC,hsub,heq,fun x hx => h0 x (hz x hx)⟩,?_⟩
  intro x hx
  by_cases h : x ∈ tsupport χ
  · simpa [V] using hg x ⟨h,hx⟩
  filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds h] with y hy
  have hy' := image_eq_zero_of_notMem_tsupport (show y ∉ tsupport χ from hy)
  change e y = _
  rw [h0 y (by simp [V,hy']),hy',zero_smul,add_zero]

/-- Smooth representatives on half spaces can be chosen uniformly on a compact
part of the plane. The thickness can depend on the function being extended. -/
theorem compactGerm {K : Set E} (hk : IsCompact K) {S : Set E} (hs : IsClosed S)
    (f : E → F) (hl : ∀ x ∈ K, ∃ g : E → F, ContDiff ℝ ∞ g ∧
      ∀ᶠ y in 𝓝 x, y ∈ S → g y = f y) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ ∀ x ∈ K, ∀ᶠ y in 𝓝 x, y ∈ S → g y = f y := by
  let U := {x | ∃ g : E → F, ContDiff ℝ ∞ g ∧ ∀ᶠ y in 𝓝 x, y ∈ S → g y = f y}
  have hu : IsOpen U := isOpen_iff_mem_nhds.mpr fun x hx => by
    obtain ⟨g,hg,he⟩ := hx
    exact he.eventually_nhds.mono fun y hy => ⟨g,hg,hy⟩
  obtain ⟨D,hd,hi,hsub⟩ := exists_compact_between hk hu (show K ⊆ U from fun x hx => hl x hx)
  obtain ⟨g,hg,he⟩ := smoothExtend (hd.isClosed.inter hs) f (by
    intro x hx
    obtain ⟨a,ha,he⟩ := hsub hx.1
    exact ⟨_,he,a,ha.contDiffOn,fun y hy => hy.1 hy.2.2⟩)
  refine ⟨g,hg,fun x hx => ?_⟩
  filter_upwards [isOpen_interior.mem_nhds (hi hx)] with y hy
  exact fun h => he ⟨interior_subset hy,h⟩

variable [FiniteDimensional ℝ F]

/-- Data in signed coordinates at a target point x. The old half uses f,
and b is the inverse transition on the handle half. -/
structure Sides (f : F × ℝ → E × ℝ) (b : E × ℝ → F × ℝ) (x : E × ℝ) : Prop where
  base : (b x).2 = 0
  meet : ∀ᶠ y in 𝓝 x, y.2 = 0 → f (b y) = y
  pos : ∀ᶠ y in 𝓝 (b x), 0 ≤ y.2 → 0 ≤ (f y).2
  neg : ∀ᶠ y in 𝓝 x, y.2 ≤ 0 → (b y).2 ≤ 0
  left : ∃ a : E × ℝ → F × ℝ, ContDiff ℝ ∞ a ∧
    ∀ᶠ y in 𝓝 (b x), 0 ≤ y.2 → a (f y) = y
  right : ∃ g : F × ℝ → E × ℝ, ContDiff ℝ ∞ g ∧
    ∀ᶠ y in 𝓝 x, y.2 ≤ 0 → g (b y) = y
  extend : ∃ g : E × ℝ → F × ℝ, ContDiff ℝ ∞ g ∧
    ∀ᶠ y in 𝓝 x, y.2 ≤ 0 → g y = b y

theorem correct {U : Set (E × ℝ)} (hu : IsOpen U)
    {f : F × ℝ → E × ℝ} (hf : ContDiff ℝ ∞ f)
    {b : E × ℝ → F × ℝ}
    {χ : E × ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (hb : range χ ⊆ Icc 0 1)
    (hk : HasCompactSupport χ) (hw : tsupport χ ⊆ U)
    (data : ∀ x ∈ tsupport χ, x.2 = 0 → Sides f b x) :
    ∃ c : Change U, ∀ x, x.2 = 0 →
      ∀ᶠ y in 𝓝 x, y.2 ≤ 0 → c.e y = y + χ y • (f (b y) - y) := by
  let K := tsupport χ ∩ {x | x.2 = 0}
  have hK : IsCompact K := hk.inter_right (isClosed_eq continuous_snd continuous_const)
  obtain ⟨g,hg,he⟩ := compactGerm hK (isClosed_le continuous_snd (continuous_const (y := 0))) b
    (fun x hx => (data x hx.1 hx.2).extend)
  have H (x) (hx : x ∈ tsupport χ) (hz : x.2 = 0) :
      (∀ᶠ y in 𝓝 x, y.2 = 0 → (f ∘ g) y = y) ∧
      Function.Injective (fderiv ℝ (f ∘ g) x) ∧
      ∀ v, 0 ≤ v.2 → 0 ≤ (fderiv ℝ (f ∘ g) x v).2 := by
    have d := data x hx hz
    have eg := he x ⟨hx,hz⟩
    have eq : g x = b x := eg.self_of_nhds hz.le
    have ez := d.meet.self_of_nhds hz
    have eg' : ∀ᶠ y in 𝓝 x, y.2 ≤ 0 → g y = b y := eg
    refine ⟨(eg'.and d.meet).mono (fun y hy hy' => (congrArg f (hy.1 hy'.le)).trans
      (hy.2 hy')),?_⟩
    have df := hf.differentiable (by simp) (g x)
    have dg := hg.differentiable (by simp) x
    rw [fderiv_comp x df dg,eq]
    constructor
    · obtain ⟨a,ha,ha'⟩ := d.left
      obtain ⟨p,hp,hp'⟩ := d.right
      have i := derivative_left (hf.differentiable (by simp) (b x))
        (ha.differentiable (by simp) _) d.base (Ici 0) (.inl rfl) ha'
      have j := derivative_left dg (hp.differentiable (by simp) _) hz (Iic 0) (.inr rfl)
        ((eg'.and hp').mono fun y hy hy' => (congrArg p (hy.1 hy')).trans (hy.2 hy'))
      exact i.comp j
    · intro v hv
      apply positive_sign (hf.differentiable (by simp) _) d.base (by rw [ez,hz]) d.pos
      apply negative_sign dg hz (eq ▸ d.base) _ v hv
      filter_upwards [eg',d.neg] with y hy h h'
      rw [hy h']
      exact h h'
  obtain ⟨c,he'⟩ := supported hu (hf.comp hg) hc hb hk hw
    (fun x hx hz => (H x hx hz).1) (fun x hx hz => (H x hx hz).2.1)
    (fun x hx hz => (H x hx hz).2.2)
  refine ⟨c,fun x hx => ?_⟩
  by_cases h : x ∈ tsupport χ
  · filter_upwards [he' x hx,he x ⟨h,hx⟩] with y hy hy' hle
    simpa only [Function.comp_apply,hy' hle] using hy
  filter_upwards [he' x hx,(isClosed_tsupport χ).isOpen_compl.mem_nhds h] with y hy hy' _
  simpa [image_eq_zero_of_notMem_tsupport (show y ∉ tsupport χ from hy')] using hy
end JointTopology.Cancellation.StepCompare.WallChange
namespace JointTopology.Cancellation.StepCompare.WallChange
open HandleData SurgeryData Set Filter Topology Surgery.Remark SmoothManifolds.ModelData Surgery.TraceCharts Surgery.TraceCharts.Prepared
open scoped ContDiff
universe u
set_option maxHeartbeats 600000
variable {n k q : ℕ} {W Y Z : Body.{u} n} {a : Wall k q → W.X}
  {A : Attachment W Y a} {B : Attachment W Z a}
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

structure Frame (A : Attachment W Y a) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    extends OpenPartialHomeomorph Y.X (E × ℝ) where
  test : ∀ {m} {s : Set (Euclidean m)} (p : s → Y.X) (x : s), ContinuousAt p x →
    p x ∈ source → (sectorPlots A.rounding id s p x ↔ Good x (toFun ∘ p))
  old : ∀ y ∈ source, y ∈ range A.old ↔ 0 ≤ (toFun y).2
  block : ∀ y ∈ source, y ∈ range A.block ↔ (toFun y).2 ≤ 0

instance : CoeFun (Frame A E) (fun _ => Y.X → E × ℝ) := ⟨fun c => c.toOpenPartialHomeomorph⟩

lemma frameOf {z : Wall k q} (c : Signed A z E) :
    ∃ C : Frame A E, A.block (wall z) ∈ C.source := by
  obtain ⟨p,hp⟩ := c.mem
  let : Nonempty c.U := ⟨p⟩
  let j := c.chart.1.toOpenPartialHomeomorph c.j
  let v := c.opened.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val
  let w := j.symm.trans v
  have hs (y) : y ∈ w.source ↔ y ∈ range c.j := by
    have e : j.target = range c.j := by simp [j]
    rw [← e]; exact ⟨fun h => h.1,fun h => ⟨h,mem_univ _⟩⟩
  have he (x : c.U) : w (c.j x) = x.val :=
    congrArg Subtype.val (j.left_inv (show x ∈ j.source from mem_univ _))
  refine ⟨⟨w,?_,?_,?_⟩,(hs _).mpr ⟨p,hp⟩⟩
  · intro m s f x hf hx
    let g := j.symm ∘ f
    have eq : c.j ∘ g =ᶠ[𝓝 x] f := by
      filter_upwards [hf.preimage_mem_nhds (w.open_source.mem_nhds hx)] with y hy
      exact j.right_inv hy.1
    have h := c.chart.2 _ m s g x rfl
    exact ⟨fun h' => h.mpr ((sector_local _ _).congr h' eq.symm),
      fun h' => (sector_local _ _).congr (h.mp h') eq⟩
  · intro y hy
    obtain ⟨x,rfl⟩ := (hs y).mp hy
    change _ ↔ 0 ≤ (w _).2
    rw [he]; exact c.old x
  · intro y hy
    obtain ⟨x,rfl⟩ := (hs y).mp hy
    change _ ↔ (w _).2 ≤ 0
    rw [he]; exact c.block x

lemma globalize [FiniteDimensional ℝ E] {U : Set E} (ho : IsOpen U) {x : E} (hx : x ∈ U)
    {f : E → F} (hf : ContDiffOn ℝ ∞ f U) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝 x] f := by
  obtain ⟨K,hk,hi,hu⟩ := exists_compact_between (isCompact_singleton (x := x)) ho
    (singleton_subset_iff.mpr hx)
  obtain ⟨g,hg,he⟩ := smoothExtend hk.isClosed f
    (fun y hy => ⟨U,ho.mem_nhds (hu hy),f,hf,fun _ _ => rfl⟩)
  exact ⟨g,hg,eventuallyEq_of_mem (mem_interior_iff_mem_nhds.mp (hi rfl))
    (fun _ h => he h)⟩

lemma readGood [FiniteDimensional ℝ E] {s : Set E} {x : E} (hx : x ∈ s)
    (f : E → F)
    (h : ∀ {m} {D : Set (Euclidean m)} (p : D → E) (z : D), p z = x →
      Good z p → (∀ y, p y ∈ s) → Good z (f ∘ p)) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ ∀ᶠ y in 𝓝 x, y ∈ s → g y = f y := by
  let l : Euclidean (Module.finrank ℝ E) ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Euclidean])
  let D := ⇑l ⁻¹' s
  let z : D := ⟨l.symm x,by simpa [D] using hx⟩
  obtain ⟨U,ho,hz,g,hg,he⟩ := h (l ∘ (Subtype.val : D → _)) z (l.apply_symm_apply x)
    ⟨univ,isOpen_univ,mem_univ _,l,l.contDiff.contDiffOn,EventuallyEq.rfl⟩ (fun y => y.property)
  obtain ⟨G,hG,e⟩ := globalize ho hz hg
  refine ⟨G ∘ l.symm,hG.comp l.symm.contDiff,?_⟩
  have h' : ∀ᶠ t in 𝓝 (l.symm x), ∀ ht : t ∈ D, g t = f (l t) := by
    have ht : ∀ᶠ t in 𝓝 z, g t.val = f (l t.val) := he
    rw [nhds_subtype,Filter.eventually_comap] at ht
    exact ht.mono fun y hy h => hy ⟨y,h⟩ rfl
  filter_upwards [l.symm.continuous.continuousAt.eventually (e.and h')] with y hy hs
  rw [Function.comp_apply,hy.1,hy.2 (by simpa [D] using hs),l.apply_symm_apply]

variable (C : Frame A E) (D : Frame B F)
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

def tr (e : Y.X ≃ₜ Z.X) := D.toOpenPartialHomeomorph ∘ e ∘ C.toOpenPartialHomeomorph.symm

lemma halfExtend (e : Y.X ≃ₜ Z.X) {x : Y.X} (hx : x ∈ C.source)
    (hy : e x ∈ D.source) {S : Set (E × ℝ)} (hs : C x ∈ S)
    (h : ∀ {m} {s : Set (Euclidean m)} (p : s → Y.X) (z : s), p z = x →
      sectorPlots A.rounding id s p z →
      (∀ᶠ y in 𝓝 z, C (p y) ∈ S) → sectorPlots B.rounding id s (e ∘ p) z) :
    ∃ g : E × ℝ → F × ℝ, ContDiff ℝ ∞ g ∧ ∀ᶠ y in 𝓝 (C x), y ∈ S → g y = tr C D e y := by
  apply readGood hs
  intro m s p z hz hp hs'
  let j := C.toOpenPartialHomeomorph
  let f := j.symm ∘ p
  have eq : f z = x := by rw [show f z = j.symm (p z) from rfl,hz]; exact j.left_inv hx
  have ht : p z ∈ j.target := hz.symm ▸ j.map_source hx
  have hc := germContinuous hp
  have hf : ContinuousAt f z := (j.continuousAt_symm ht).comp hc
  have he : j ∘ f =ᶠ[𝓝 z] p := by
    filter_upwards [hc.preimage_mem_nhds (j.open_target.mem_nhds ht)] with y hy using j.right_inv hy
  apply (D.test (e ∘ f) z (e.continuous.continuousAt.comp hf) (by rwa [Function.comp_apply,eq])).mp
  apply h f z eq
  · apply (C.test f z hf (by rwa [eq])).mpr
    obtain ⟨U,ho,hz,g,hg,he'⟩ := hp
    exact ⟨U,ho,hz,g,hg,he'.trans he.symm⟩
  · exact he.mono fun y h => by change (j ∘ f) y ∈ S; rw [h]; exact hs' y

lemma liftSide {X : Type*} {T : Plots X} {j : X → Y.X} {e : Y.X ≃ₜ Z.X}
    (hj : Function.Injective j) (ha : Preserves T (sectorPlots A.rounding id) j)
    (hb : Preserves T (sectorPlots B.rounding id) (e ∘ j))
    {m} {s : Set (Euclidean m)} (p : s → Y.X) (z : s)
    (hp : sectorPlots A.rounding id s p z)
    (hr : ∀ᶠ y in 𝓝 z, p y ∈ range j) : sectorPlots B.rounding id s (e ∘ p) z := by
  let : Nonempty X := ⟨hr.self_of_nhds.choose⟩
  let g := Function.invFun j ∘ p
  have eq : j ∘ g =ᶠ[𝓝 z] p := hr.mono fun _ hy => Function.invFun_eq hy
  exact (sector_local _ _).congr ((hb _ m s g z rfl).mp
    ((ha _ m s g z rfl).mpr ((sector_local _ _).congr hp eq.symm))) (eq.fun_comp e)

end JointTopology.Cancellation.StepCompare.WallChange
namespace JointTopology.Cancellation.StepCompare.WallChange
open HandleData SurgeryData Set Filter Topology Surgery.Remark SmoothManifolds.ModelData Surgery.TraceCharts Surgery.TraceCharts.Prepared
open scoped ContDiff
universe u
set_option maxHeartbeats 600000
variable {n k q : ℕ} {W Y Z : Body.{u} n} {a : Wall k q → W.X}
  {A : Attachment W Y a} {B : Attachment W Z a}
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def rev (I : Identification A B) : Identification B A where
  old := I.old.symm
  block := I.block.symm
  oldSmooth := I.oldSmooth.inv
  blockSmooth := I.blockSmooth.inv
  e := I.e.symm
  onOld := fun x => I.e.symm_apply_eq.mpr (by rw [I.onOld,Homeomorph.apply_symm_apply])
  onBlock := fun x => I.e.symm_apply_eq.mpr (by rw [I.onBlock,Homeomorph.apply_symm_apply])
  radius := I.radius
  pos := I.pos
  small₁ := I.small₂
  small₂ := I.small₁
  align := fun z p q hp eq => I.e.symm_apply_eq.mpr
    (I.align z q p (eq ▸ hp) eq.symm).symm

variable (I : Identification A B) (C : Frame A E) (D : Frame B F)
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

lemma halves {x : Y.X} (hx : x ∈ C.source) (hy : I.e x ∈ D.source)
    (hz : (C x).2 = 0) :
    (∃ f : E × ℝ → F × ℝ, ContDiff ℝ ∞ f ∧
      ∀ᶠ y in 𝓝 (C x), 0 ≤ y.2 → f y = tr C D I.e y) ∧
    (∃ f : E × ℝ → F × ℝ, ContDiff ℝ ∞ f ∧
      ∀ᶠ y in 𝓝 (C x), y.2 ≤ 0 → f y = tr C D I.e y) := by
  constructor
  · apply halfExtend C D I.e hx hy (S := {v | 0 ≤ v.2}) hz.ge
    intro m s p z he hp hr
    have h : I.e ∘ A.old = B.old ∘ I.old := funext I.onOld
    apply liftSide A.oldEmb.injective (old_preserves A)
      (by rw [h]; exact Preserves.comp (old_preserves B) I.oldSmooth) p z hp
    filter_upwards [hr,(sector_cont _ hp).preimage_mem_nhds
      (C.open_source.mem_nhds (show p z ∈ C.source by rwa [he]))] with y h₁ h₂
    exact (C.old _ h₂).mpr h₁
  · apply halfExtend C D I.e hx hy (S := {v | v.2 ≤ 0}) hz.le
    intro m s p z he hp hr
    have h : I.e ∘ A.block = B.block ∘ I.block := funext I.onBlock
    apply liftSide A.blockEmb.injective (block_preserves A)
      (by rw [h]; exact Preserves.comp (block_preserves B) I.blockSmooth) p z hp
    filter_upwards [hr,(sector_cont _ hp).preimage_mem_nhds
      (C.open_source.mem_nhds (show p z ∈ C.source by rwa [he]))] with y h₁ h₂
    exact (C.block _ h₂).mpr h₁

lemma tr_point (e : Y.X ≃ₜ Z.X) {x : Y.X} (hx : x ∈ C.source) :
    tr C D e (C x) = D (e x) := by
  simp only [tr,Function.comp_apply,C.toOpenPartialHomeomorph.left_inv hx]

lemma tr_near {x : Y.X} (hx : x ∈ C.source) (hy : I.e x ∈ D.source) :
    ∀ᶠ y in 𝓝 (C x), tr D C I.e.symm (tr C D I.e y) = y ∧
      (0 ≤ y.2 → 0 ≤ (tr C D I.e y).2) ∧ (y.2 ≤ 0 → (tr C D I.e y).2 ≤ 0) := by
  let j := C.toOpenPartialHomeomorph
  let l := D.toOpenPartialHomeomorph
  have ht := j.map_source hx
  have hm : I.e (j.symm (j x)) ∈ l.source := by rwa [j.left_inv hx]
  filter_upwards [j.open_target.mem_nhds ht,(I.e.continuous.continuousAt.comp
    (j.continuousAt_symm ht)).preimage_mem_nhds (l.open_source.mem_nhds hm)] with y h k
  change I.e (j.symm y) ∈ l.source at k
  have he := j.right_inv h
  refine ⟨?_,fun a => (D.old _ k).mp ?_,fun a => (D.block _ k).mp ?_⟩
  · change j (I.e.symm (l.symm (l (I.e (j.symm y))))) = y
    rw [l.left_inv k,Homeomorph.symm_apply_apply,he]
  · obtain ⟨v,hv⟩ := (C.old _ (j.map_target h)).mpr
      (show 0 ≤ (j (j.symm y)).2 by rwa [he])
    exact ⟨_,(I.onOld v).symm.trans (congrArg I.e hv)⟩
  · obtain ⟨v,hv⟩ := (C.block _ (j.map_target h)).mpr
      (show (j (j.symm y)).2 ≤ 0 by rwa [he])
    exact ⟨_,(I.onBlock v).symm.trans (congrArg I.e hv)⟩

lemma tr_cont (e : Y.X ≃ₜ Z.X) {x : Y.X} (hx : x ∈ C.source) (hy : e x ∈ D.source) :
    ContinuousAt (tr C D e) (C x) := by
  let j := C.toOpenPartialHomeomorph
  have h : e (j.symm (j x)) ∈ D.source := by rwa [j.left_inv hx]
  have u := e.continuous.continuousAt.comp (j.continuousAt_symm (j.map_source hx))
  have v := (D.toOpenPartialHomeomorph.continuousAt h).comp (f := e ∘ j.symm) u
  exact v

lemma plane {x : Y.X} (hx : x ∈ C.source) (hy : I.e x ∈ D.source)
    (hz : (C x).2 = 0) : (D (I.e x)).2 = 0 := by
  rw [← tr_point C D I.e hx]
  have h := (tr_near I C D hx hy).self_of_nhds
  exact le_antisymm (h.2.2 hz.le) (h.2.1 hz.ge)

lemma getSides {x : Y.X} (hx : x ∈ C.source) (hy : I.e x ∈ D.source)
    (hz : (C x).2 = 0) {f : E × ℝ → F × ℝ}
    (hf : ∀ᶠ y in 𝓝 (C x), 0 ≤ y.2 → f y = tr C D I.e y) :
    Sides f (tr D C I.e.symm) (D (I.e x)) := by
  have hz' := plane I C D hx hy hz
  have h' : (rev I).e (I.e x) ∈ C.source := by
    change I.e.symm (I.e x) ∈ _
    rwa [Homeomorph.symm_apply_apply]
  have n := tr_near I C D hx hy
  have m := tr_near (rev I) D C hy h'
  have eq : tr D C I.e.symm (D (I.e x)) = C x := by
    rw [tr_point D C I.e.symm hy,Homeomorph.symm_apply_apply]
  have c := (tr_cont C D I.e hx hy).tendsto
  rw [tr_point C D I.e hx] at c
  have d := (tr_cont D C I.e.symm hy h').tendsto
  rw [eq] at d
  refine ⟨by rw [eq]; exact hz,?_,?_,m.mono (fun y h => h.2.2),?_,?_,
    (halves (rev I) D C hy h' hz').2⟩
  · filter_upwards [m,d.eventually hf] with y h h₁ he
    exact (h₁ (h.2.1 he.ge)).trans h.1
  · rw [eq]
    filter_upwards [hf,n] with y h h₁ he
    rw [h he]
    exact h₁.2.1 he
  · obtain ⟨a,ha,e⟩ := (halves (rev I) D C hy h' hz').1
    refine ⟨a,ha,?_⟩
    rw [eq]
    filter_upwards [hf,n,c.eventually e] with y h h₁ h₂ he
    rw [h he]
    exact (h₂ (h₁.2.1 he)).trans h₁.1
  · obtain ⟨g,hg,e⟩ := (halves I C D hx hy hz).2
    refine ⟨g,hg,?_⟩
    filter_upwards [m,d.eventually e] with y h h₁ he
    exact (h₁ (h.2.2 he)).trans h.1

end JointTopology.Cancellation.StepCompare.WallChange
namespace JointTopology.Cancellation.StepCompare.WallChange
open HandleData SurgeryData Set Filter Topology Surgery.Remark SmoothManifolds.ModelData Surgery.TraceCharts Surgery.TraceCharts.Prepared
open scoped ContDiff
universe u
set_option maxHeartbeats 600000
variable {n k q : ℕ} {W Y Z : Body.{u} n} {a : Wall k q → W.X}
  {A : Attachment W Y a} {B : Attachment W Z a}
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]


lemma goodComp {m} {s : Set (Euclidean m)} {x : s} {p : s → E} {f : E → F} {g : s → F}
    (h : Good x p) (hf : ContDiff ℝ ∞ f) (he : f ∘ p =ᶠ[𝓝 x] g) : Good x g := by
  obtain ⟨U,ho,hx,a,ha,ea⟩ := h
  exact ⟨U,ho,hx,f ∘ a,hf.comp_contDiffOn ha,(ea.fun_comp f).trans he⟩

variable (C : Frame A E) (D : Frame B F)

lemma viaCharts {e : Y.X ≃ₜ Z.X} {x : Y.X} (hx : x ∈ C.source)
    (hy : e x ∈ D.source) {f : E × ℝ → F × ℝ} (hf : ContDiff ℝ ∞ f)
    {g : F × ℝ → E × ℝ} (hg : ContDiff ℝ ∞ g)
    (he : ∀ᶠ y in 𝓝 x, D (e y) = f (C y))
    (hi : ∀ᶠ y in 𝓝 x, g (D (e y)) = C y) :
    matchesAt (sectorPlots A.rounding id) (sectorPlots B.rounding id) e x := by
  intro m s p z hz
  have h (hc : ContinuousAt p z) := C.test p z hc (by rwa [hz])
  have h' (hc : ContinuousAt (e ∘ p) z) := D.test (e ∘ p) z hc (by rwa [Function.comp_apply,hz])
  subst x
  constructor
  · intro hp
    have hc := sector_cont _ hp
    apply (h' (e.continuous.continuousAt.comp hc)).mpr
    exact goodComp ((h hc).mp hp) hf ((hc.eventually he).mono fun y h => h.symm)
  · intro hp
    have hc := sector_cont _ hp
    have hc' := e.isEmbedding.continuousAt_iff.mpr hc
    exact (h hc').mpr (goodComp ((h' hc).mp hp) hg (hc'.eventually hi))

variable [FiniteDimensional ℝ F]

structure Moved {U : Set (F × ℝ)} (c : Change U) where
  ψ : Z.X ≃ₜ Z.X
  smooth : Preserves (sectorPlots B.rounding id) (sectorPlots B.rounding id) ψ
  wall : ∀ z, ψ (B.block (wall z)) = B.block (wall z)
  side : ∀ y, y ∈ range B.block ↔ ψ y ∈ range B.block
  inChart : ∀ y ∈ D.source, D (ψ y) = c.e (D y)
  outside : ∀ y, y ∉ D.toOpenPartialHomeomorph.symm '' c.C → ψ y = y

theorem move (hz : CompactSpace Z.X) {U : Set (F × ℝ)} (hu : U ⊆ D.target)
    (c : Change U) : Nonempty (Moved D c) := by
  let : T2Space Z.X := Z.smooth.topologicalManifold.hausdorff
  let d := D.toOpenPartialHomeomorph
  have sub : c.C ⊆ d.target := c.sub.trans hu
  have h (x) : x ∈ d.target ↔ c.e x ∈ d.target := by
    constructor
    · intro hx
      by_contra hn
      have he := c.e.injective (c.fixed _ (mt (@sub _) hn))
      exact hn (he.symm ▸ hx)
    · intro hx
      by_contra hn
      rw [c.fixed x (mt (@sub _) hn)] at hx
      exact hn hx
  let t : d.target ≃ₜ d.target := c.e.subtype h
  let j := fun y : d.target => d.symm y.val
  have hj : IsOpenEmbedding j := d.symm.isOpenEmbedding_restrict
  have hr : range (Homeomorph.refl Z.X ∘ j) = range (j ∘ t) := by
    change range j = _
    rw [range_comp,t.surjective.range_eq,image_univ]
  have hk := (c.compact.image_of_continuousOn (d.continuousOn_symm.mono sub)).isClosed
  obtain ⟨ψ,hψ,hout⟩ := replaceChart (Homeomorph.refl _) hj (hj.comp t.isOpenEmbedding) hr hk
    (by rintro _ ⟨x,hx,rfl⟩;exact ⟨⟨x,sub hx⟩,rfl⟩)
    (fun x hx => congrArg d.symm (c.fixed x.val (fun h => hx ⟨_,h,rfl⟩)))
  have eq (y) (hy : y ∈ d.source) : ψ y = d.symm (c.e (d y)) := by
    have he : ψ (d.symm (d y)) = d.symm (c.e (d y)) := congrFun hψ ⟨_,d.map_source hy⟩
    rwa [d.left_inv hy] at he
  have val (y) (hy : y ∈ d.source) : d (ψ y) = c.e (d y) := by
    rw [eq y hy,d.right_inv ((h _).mp (d.map_source hy))]
  have off (y) (hy : y ∉ d.source) : y ∉ d.symm '' c.C := by
    rintro ⟨x,hx,rfl⟩
    exact hy (d.map_target (sub hx))
  refine ⟨⟨ψ,?_,?_,?_,val,hout⟩⟩
  · intro y
    by_cases hy : y ∈ d.source
    · have ht : ψ y ∈ d.source := by rw [eq y hy]; exact d.map_target ((h _).mp (d.map_source hy))
      apply viaCharts D D hy ht c.smooth c.inverse
      · exact (eventually_mem_nhds_iff.mpr (d.open_source.mem_nhds hy)).mono
          fun x hx => val x (mem_of_mem_nhds hx)
      · filter_upwards [d.open_source.mem_nhds hy] with x hx
        exact (congrArg c.e.symm (val x hx)).trans (c.e.symm_apply_apply _)
    · intro m s p z he
      have hq (hc : ContinuousAt p z) : ψ ∘ p =ᶠ[𝓝 z] p := by
        filter_upwards [hc.preimage_mem_nhds (hk.isOpen_compl.mem_nhds
          (show p z ∉ d.symm '' c.C by rw [he];exact off y hy))] with x hx using hout _ hx
      exact ⟨fun hp => (sector_local _ _).congr hp (hq (sector_cont _ hp)).symm,
        fun hp => (sector_local _ _).congr hp (hq (ψ.isEmbedding.continuousAt_iff.mpr
          (sector_cont _ hp)))⟩
  · intro z
    by_cases hy : B.block (wall z) ∈ d.source
    · have hh : (d (B.block (wall z))).2 = 0 := le_antisymm
        ((D.block _ hy).mp (mem_range_self _))
        ((D.old _ hy).mp ⟨_,(B.meet _ _).mpr ⟨z,rfl,rfl⟩⟩)
      rw [eq _ hy,c.plane _ hh,d.left_inv hy]
    exact hout _ (off _ hy)
  · intro y
    by_cases hy : y ∈ d.source
    · have ht : ψ y ∈ d.source := by rw [eq y hy]; exact d.map_target ((h _).mp (d.map_source hy))
      rw [D.block _ hy,D.block _ ht]
      change (d y).2 ≤ 0 ↔ (d (ψ y)).2 ≤ 0
      rw [val y hy,c.side]
    exact iff_of_eq (congrArg (· ∈ range B.block) (show ψ y = y from hout _ (off _ hy)).symm)

end JointTopology.Cancellation.StepCompare.WallChange
namespace JointTopology.Cancellation.StepCompare.WallChange
open HandleData SurgeryData Set Filter Topology Surgery.Remark SmoothManifolds.ModelData Surgery.TraceCharts Surgery.TraceCharts.Prepared
open scoped ContDiff
universe u
set_option maxHeartbeats 600000
variable {n k q : ℕ} {W Y Z : Body.{u} n} {a : Wall k q → W.X}
  {A : Attachment W Y a} {B : Attachment W Z a}
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]


def edge (B : Attachment W Z a) := range (fun z : Rim k q => B.block (wall (rim z)))

lemma edgeCompact (B : Attachment W Z a) : IsCompact (edge B) := by
  let : CompactSpace (HandleData.Sphere k) := Surgery.Radial.sphereCompact
  let : CompactSpace (HandleData.Sphere q) := Surgery.Radial.sphereCompact
  apply isCompact_range
  apply B.blockEmb.continuous.comp
  unfold wall rim
  fun_prop

lemma edgePoint (B : Attachment W Z a) (z : Rim k q) (p : angle B.rounding.radius)
    (hp : p.val = (0,0)) : sharp B.rounding (z,p) = B.block (wall (rim z)) := by
  let b : quadrant B.rounding.radius :=
    ⟨p.val,p.property.1,by rw [hp];exact ⟨le_rfl,le_rfl⟩⟩
  exact (B.rounding.blockChart (z,b)).symm.trans
    (congrArg B.block (B.rounding.center (z,b) hp))

lemma rimWidth (B : Attachment W Z a) (S : Set Z.X) (hs : IsClosed S)
    (h : ∀ x ∈ S, x ∉ edge B) :
    ∃ r : ℝ, 0 < r ∧ ∀ z (p : angle B.rounding.radius),
      p.val ∈ square r → sharp B.rounding (z,p) ∉ S := by
  let : CompactSpace (HandleData.Sphere k) := Surgery.Radial.sphereCompact
  let : CompactSpace (HandleData.Sphere q) := Surgery.Radial.sphereCompact
  have hr := B.rounding.pos.trans B.rounding.small
  let o : angle B.rounding.radius := ⟨(0,0),⟨by simpa using hr,by simpa using hr⟩,Or.inl le_rfl⟩
  obtain ⟨s,t,_,ht,h₁,h₂,h₃⟩ := generalized_tube_lemma (isCompact_univ (X := Rim k q))
    (isCompact_singleton (x := o)) (hs.isOpen_compl.preimage (sharp_open B.rounding).continuous)
    (by
      rintro ⟨z,p⟩ ⟨_,hp⟩
      change p = o at hp
      subst p
      exact fun e => h _ e ⟨z,(edgePoint B z o rfl).symm⟩)
  obtain ⟨r,hr',hm⟩ := Metric.mem_nhds_iff.mp (ht.mem_nhds (h₂ rfl))
  refine ⟨r,hr',fun z p hp => h₃ (show (z,p) ∈ s ×ˢ t from ⟨h₁ (mem_univ _),hm ?_⟩)⟩
  change dist p.val ((0,0) : Plane) < r
  rw [Prod.dist_eq,max_lt_iff]
  simpa [Real.dist_eq,square] using hp

variable {D : Frame B F} {U : Set (F × ℝ)} {c : Change U} (m : Moved D c)

lemma restrictBlock :
    ∃ G : Handle k q ≃ₜ Handle k q, Preserves (handlePlots k q) (handlePlots k q) G ∧
      (∀ z, G (wall z) = wall z) ∧ ∀ p, B.block (G p) = m.ψ (B.block p) := by
  let j := B.blockEmb.toHomeomorph
  let t : range B.block ≃ₜ range B.block := m.ψ.subtype m.side
  let G := (j.trans t).trans j.symm
  have h (p) : B.block (G p) = m.ψ (B.block p) :=
    congrArg Subtype.val (j.apply_symm_apply (t (j p)))
  refine ⟨G,?_,fun z => B.blockEmb.injective ((h _).trans (m.wall z)),h⟩
  have he : B.block ∘ G = m.ψ ∘ B.block := funext h
  intro p n s f x _
  have hp := (block_preserves B _ n s (G ∘ f) x rfl).symm
  rw [← Function.comp_assoc,he] at hp
  exact ((Preserves.comp m.smooth (block_preserves B)) _ n s f x rfl).trans hp

structure Update (I : Identification A B) (D : Frame B F) {U : Set (F × ℝ)} (c : Change U) where
  J : Identification A B
  same : J.old = I.old
  off : ∀ y, I.e y ∉ D.toOpenPartialHomeomorph.symm '' c.C → J.e y = I.e y
  expr : ∀ y, I.e y ∈ D.source → I.e y ∈ range B.block →
    D (J.e y) = c.e (D (I.e y))

lemma update (I : Identification A B) (hu : U ⊆ D.target)
    (hedge : ∀ y ∈ U, D.toOpenPartialHomeomorph.symm y ∉ edge B)
    (M : Moved D c) : Nonempty (Update I D c) := by
  let : T2Space Z.X := Z.smooth.topologicalManifold.hausdorff
  let d := D.toOpenPartialHomeomorph
  let S := d.symm '' c.C
  have hs : IsClosed S := (c.compact.image_of_continuousOn
    (d.continuousOn_symm.mono (c.sub.trans hu))).isClosed
  obtain ⟨r,hr,hfix⟩ := rimWidth B S hs (by
    rintro _ ⟨x,hx,rfl⟩
    exact hedge x (c.sub hx))
  obtain ⟨G,hG,hwall,he⟩ := restrictBlock M
  obtain ⟨L,lo,lb⟩ := quotientComparison B.toPushout B.toPushout
    (Homeomorph.refl _) G (Equiv.refl _) (fun _ => rfl) hwall
  have eq (y) (hy : y ∈ range B.block) : L y = M.ψ y := by
    obtain ⟨p,rfl⟩ := hy
    exact (lb p).trans (he p)
  have fix (y) (hy : y ∉ S) : L y = y := by
    obtain ⟨p|p,rfl⟩ := B.quotientMap.surjective y
    · exact lo p
    exact (eq _ (mem_range_self p)).trans (M.outside _ hy)
  have align : Aligned A.rounding B.rounding (I.e.trans L) (min I.radius r) := by
    intro z p q hp hpq
    change L (I.e _) = _
    rw [I.align _ p q (Graph.square_mono (min_le_left _ _) hp) hpq]
    exact fix _ (hfix z q (hpq ▸ Graph.square_mono (min_le_right _ _) hp))
  have pc := Preserves.comp hG I.blockSmooth
  refine ⟨⟨⟨I.old,I.block.trans G,I.oldSmooth,pc,I.e.trans L,
    fun x => (congrArg L (I.onOld x)).trans (lo _),
    fun x => (congrArg L (I.onBlock x)).trans (lb _),_,lt_min I.pos hr,
    (min_le_left _ _).trans I.small₁,(min_le_left _ _).trans I.small₂,align⟩,
    rfl,fun y => fix _,?_⟩⟩
  intro y hy hb
  exact (congrArg d (eq _ hb)).trans (M.inChart _ hy)

end JointTopology.Cancellation.StepCompare.WallChange
namespace JointTopology.Cancellation.StepCompare.WallChange
open HandleData SurgeryData Set Filter Topology Surgery.Remark SmoothManifolds.ModelData Surgery.TraceCharts Surgery.TraceCharts.Prepared
open scoped ContDiff
universe u
set_option maxHeartbeats 600000
variable {n k q : ℕ} {W Y Z : Body.{u} n} {a : Wall k q → W.X}
  {A : Attachment W Y a} {B : Attachment W Z a}
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]


variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

lemma inverseGerm {f : E → F} {x : E} (hf : ContDiff ℝ ∞ f)
    (hi : Function.Injective (fderiv ℝ f x)) {g : F → E} {y : F}
    (hj : Function.Injective (fderiv ℝ g y)) :
    ∃ h : F → E, ContDiff ℝ ∞ h ∧ ∀ᶠ z in 𝓝 x, h (f z) = z := by
  let l : F ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq (le_antisymm
    (LinearMap.finrank_le_finrank_of_injective (f := (fderiv ℝ g y).toLinearMap) hj)
    (LinearMap.finrank_le_finrank_of_injective (f := (fderiv ℝ f x).toLinearMap) hi))
  have h := l.contDiff.comp hf
  have i : Function.Injective (fderiv ℝ (l ∘ f) x) := by
    rw [fderiv_comp x l.differentiableAt (hf.differentiable (by simp) x)]
    rw [l.hasFDerivAt.fderiv]
    exact l.injective.comp hi
  obtain ⟨j,hx,he,hj⟩ := Surgery.Radial.smoothInverse isOpen_univ h.contDiffOn (mem_univ x) i
  obtain ⟨a,ha,ea⟩ := globalize j.open_target (j.map_source hx) hj
  refine ⟨a ∘ l,ha.comp l.contDiff,?_⟩
  filter_upwards [(j.continuousAt hx).eventually ea,j.open_source.mem_nhds hx] with z hz hz'
  have eq := hz.trans (j.left_inv hz')
  rwa [he] at eq

variable (I : Identification A B) (C : Frame A E) (D : Frame B F)

lemma smoothTest {x : Y.X} (hx : x ∈ C.source) (hy : I.e x ∈ D.source)
    (hz : (C x).2 = 0) {f : E × ℝ → F × ℝ} (hf : ContDiff ℝ ∞ f)
    (he : ∀ᶠ y in 𝓝 (C x), f y = tr C D I.e y) :
    matchesAt (sectorPlots A.rounding id) (sectorPlots B.rounding id) I.e x := by
  have hz' := plane I C D hx hy hz
  have h' : (rev I).e (I.e x) ∈ C.source := by
    change I.e.symm (I.e x) ∈ _
    rwa [Homeomorph.symm_apply_apply]
  obtain ⟨a,ha,ea⟩ := (halves (rev I) D C hy h' hz').1
  have n := tr_near I C D hx hy
  have m := tr_near (rev I) D C hy h'
  have c := (tr_cont C D I.e hx hy).tendsto
  rw [tr_point C D I.e hx] at c
  have d := (tr_cont D C I.e.symm hy h').tendsto
  rw [tr_point D C I.e.symm hy,Homeomorph.symm_apply_apply] at d
  have i := derivative_left (hf.differentiable (by simp) (C x)) (ha.differentiable (by simp) _)
    hz (Ici 0) (.inl rfl) (by
      filter_upwards [n,he,c.eventually ea] with y h h₁ h₂ h₃
      rw [h₁]
      exact (h₂ (h.2.1 h₃)).trans h.1)
  have j := derivative_left (ha.differentiable (by simp) (D (I.e x))) (hf.differentiable (by simp) _)
    hz' (Ici 0) (.inl rfl) (by
      filter_upwards [m,ea,d.eventually he] with y h h₁ h₂ h₃
      rw [h₁ h₃]
      exact h₂.trans h.1)
  obtain ⟨g,hg,eg⟩ := inverseGerm hf i j
  have eq : ∀ᶠ y in 𝓝 x, D (I.e y) = f (C y) := by
    filter_upwards [C.open_source.mem_nhds hx,(C.toOpenPartialHomeomorph.continuousAt hx).eventually he]
      with y hy e
    exact (tr_point C D I.e hy).symm.trans e.symm
  apply viaCharts C D hx hy hf hg eq
  filter_upwards [eq,(C.toOpenPartialHomeomorph.continuousAt hx).eventually eg] with y e e'
  rw [e];exact e'

lemma readSmooth {x : Y.X} (hx : x ∈ C.source) (hy : I.e x ∈ D.source)
    (h : matchesAt (sectorPlots A.rounding id) (sectorPlots B.rounding id) I.e x) :
    ∃ g : E × ℝ → F × ℝ, ContDiff ℝ ∞ g ∧ ∀ᶠ y in 𝓝 (C x), g y = tr C D I.e y := by
  obtain ⟨g,hg,e⟩ := halfExtend C D I.e hx hy (mem_univ _)
    (fun p z he hp _ => (h _ _ p z he).mp hp)
  exact ⟨g,hg,e.mono fun _ h => h (mem_univ _)⟩

end JointTopology.Cancellation.StepCompare.WallChange
namespace JointTopology.Cancellation.StepCompare.WallChange
open HandleData SurgeryData Set Filter Topology Surgery.Remark SmoothManifolds.ModelData Surgery.TraceCharts Surgery.TraceCharts.Prepared
open scoped ContDiff
universe u
set_option maxHeartbeats 600000
variable {n k q : ℕ} {W Y Z : Body.{u} n} {a : Wall k q → W.X}
  {A : Attachment W Y a} {B : Attachment W Z a}
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]


lemma sameOld {I J : Identification A B} (h : J.old = I.old)
    {x : Y.X} (hx : x ∈ range A.old) : J.e x = I.e x := by
  obtain ⟨y,rfl⟩ := hx
  rw [J.onOld,I.onOld,h]

lemma sameInverse {I J : Identification A B} (h : J.old = I.old)
    {x : Z.X} (hx : x ∈ range B.old) : J.e.symm x = I.e.symm x :=
  sameOld (I := rev I) (J := rev J) (congrArg Homeomorph.symm h) hx

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {I : Identification A B} {C : Frame A E} {D : Frame B F}
  {U : Set (F × ℝ)} {c : Change U} (M : Update I D c)
  {x : Y.X} {f : E × ℝ → F × ℝ} {χ : F × ℝ → ℝ}

lemma updateGerm (hx : x ∈ C.source) (hy : I.e x ∈ D.source) (hz : (C x).2 = 0)
    (hf : ∀ᶠ y in 𝓝 (C x), 0 ≤ y.2 → f y = tr C D I.e y)
    (hc : ∀ᶠ y in 𝓝 (D (I.e x)), y.2 ≤ 0 →
      c.e y = y + χ y • (f (tr D C I.e.symm y) - y)) :
    ∀ᶠ y in 𝓝 (C x), tr C D M.J.e y =
      tr C D I.e y + χ (tr C D I.e y) • (f y - tr C D I.e y) := by
  let j := C.toOpenPartialHomeomorph
  have h := (tr_cont C D I.e hx hy).tendsto
  rw [tr_point C D I.e hx] at h
  have h' := (I.e.continuous.continuousAt.comp (j.continuousAt_symm (j.map_source hx))).tendsto
  rw [Function.comp_apply,j.left_inv hx] at h'
  filter_upwards [hf,h.eventually hc,tr_near I C D hx hy,j.open_target.mem_nhds (j.map_source hx),
    h' (D.open_source.mem_nhds hy)] with y he he' hn h₁ h₂
  have hs := j.map_target h₁
  rcases le_total 0 y.2 with hpos|hneg
  · have hp := (C.old _ hs).mpr (show 0 ≤ (j (j.symm y)).2 by rwa [j.right_inv h₁])
    have eq : tr C D M.J.e y = tr C D I.e y := congrArg D (sameOld M.same hp)
    rw [eq,he hpos,sub_self,smul_zero,add_zero]
  · have hblock := (D.block _ h₂).mpr (hn.2.2 hneg)
    exact (M.expr _ h₂ hblock).trans ((he' (hn.2.2 hneg)).trans (by rw [hn.1]))

lemma updatedTest (hx : x ∈ C.source) (hy : I.e x ∈ D.source) (hz : (C x).2 = 0)
    (hfs : ContDiff ℝ ∞ f) (hcs : ContDiff ℝ ∞ χ)
    (hf : ∀ᶠ y in 𝓝 (C x), 0 ≤ y.2 → f y = tr C D I.e y)
    (hc : ∀ᶠ y in 𝓝 (D (I.e x)), y.2 ≤ 0 →
      c.e y = y + χ y • (f (tr D C I.e.symm y) - y))
    (h : (∀ᶠ y in 𝓝 (D (I.e x)), χ y = 1) ∨
      matchesAt (sectorPlots A.rounding id) (sectorPlots B.rounding id) I.e x) :
    matchesAt (sectorPlots A.rounding id) (sectorPlots B.rounding id) M.J.e x := by
  have e := updateGerm M hx hy hz hf hc
  have hy' : M.J.e x ∈ D.source := by
    rw [sameOld M.same ((C.old _ hx).mpr hz.ge)]
    exact hy
  rcases h with h|h
  · apply smoothTest M.J C D hx hy' hz hfs
    have ht := (tr_cont C D I.e hx hy).tendsto
    rw [tr_point C D I.e hx] at ht
    filter_upwards [e,ht.eventually h] with y he hh
    rw [he,hh,one_smul,add_sub_cancel]
  · obtain ⟨g,hg,he⟩ := readSmooth I C D hx hy h
    apply smoothTest M.J C D hx hy' hz (hg.add ((hcs.comp hg).smul (hfs.sub hg)))
    filter_upwards [he,e] with y hh he'
    change g y + χ (g y) • (f y - g y) = _
    rw [hh,he']

lemma offTest (hs : U ⊆ D.target)
    (hy : I.e x ∉ D.toOpenPartialHomeomorph.symm '' c.C)
    (h : matchesAt (sectorPlots A.rounding id) (sectorPlots B.rounding id) I.e x) :
    matchesAt (sectorPlots A.rounding id) (sectorPlots B.rounding id) M.J.e x := by
  let : T2Space Z.X := Z.smooth.topologicalManifold.hausdorff
  have hk := (c.compact.image_of_continuousOn
    (D.toOpenPartialHomeomorph.continuousOn_symm.mono (c.sub.trans hs))).isClosed
  intro m s p z hz
  have eq (hp : ContinuousAt p z) : M.J.e ∘ p =ᶠ[𝓝 z] I.e ∘ p := by
    have ht := I.e.continuous.continuousAt.comp hp
    filter_upwards [ht.preimage_mem_nhds (hk.isOpen_compl.mem_nhds
      (by rw [Function.comp_apply,hz];exact hy))] with y h using M.off _ h
  apply (h _ _ p z hz).trans
  exact ⟨fun hp => (sector_local _ _).congr hp
      (eq (I.e.isEmbedding.continuousAt_iff.mpr (sector_cont _ hp))).symm,
    fun hp => (sector_local _ _).congr hp
      (eq (M.J.e.isEmbedding.continuousAt_iff.mpr (sector_cont _ hp)))⟩

end JointTopology.Cancellation.StepCompare.WallChange
namespace JointTopology.Cancellation.StepCompare.WallChange
open HandleData SurgeryData Set Filter Topology Surgery.Remark SmoothManifolds.ModelData Surgery.TraceCharts Surgery.TraceCharts.Prepared
open scoped ContDiff
universe u
set_option maxHeartbeats 600000
variable {n k q : ℕ} {W Y Z : Body.{u} n} {a : Wall k q → W.X}
  {A : Attachment W Y a} {B : Attachment W Z a}
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]


variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  (I : Identification A B) (C : Frame A E) (D : Frame B F)

structure Region (x : Y.X) where
  U : Set (F × ℝ)
  opened : IsOpen U
  center : D (I.e x) ∈ U
  sub : U ⊆ D.target
  away : ∀ y ∈ U, D.toOpenPartialHomeomorph.symm y ∉ edge B
  f : E × ℝ → F × ℝ
  smooth : ContDiff ℝ ∞ f
  fits : ∀ J : Identification A B, J.old = I.old →
    ∀ y ∈ U, y.2 = 0 → ∃ w, w ∈ C.source ∧ J.e w ∈ D.source ∧
      D (J.e w) = y ∧ (C w).2 = 0 ∧
      ∀ᶠ t in 𝓝 (C w), 0 ≤ t.2 → f t = tr C D J.e t

lemma region {x : Y.X} (hx : x ∈ C.source) (hy : I.e x ∈ D.source)
    (hz : (C x).2 = 0) (he : I.e x ∉ edge B) : Nonempty (Region I C D x) := by
  let : T2Space Z.X := Z.smooth.topologicalManifold.hausdorff
  obtain ⟨f,hf,ef⟩ := (halves I C D hx hy hz).1
  let d := D.toOpenPartialHomeomorph
  let j := C.toOpenPartialHomeomorph
  let b := I.e.symm ∘ d.symm
  have h : ∀ᶠ y in 𝓝 (D (I.e x)), y ∈ d.target ∧ d.symm y ∉ edge B ∧
      b y ∈ j.source ∧ (∀ᶠ t in 𝓝 (C (b y)), 0 ≤ t.2 → f t = tr C D I.e t) := by
    have ht := d.map_source hy
    have hd := (d.continuousAt_symm ht).tendsto
    rw [d.left_inv hy] at hd
    have hb := I.e.symm.continuous.continuousAt.tendsto.comp hd
    rw [Homeomorph.symm_apply_apply] at hb
    have hc := (j.continuousAt hx).tendsto.comp hb
    exact (eventually_mem_set.mpr (d.open_target.mem_nhds ht)).and
      ((hd.eventually (eventually_mem_set.mpr ((edgeCompact B).isClosed.isOpen_compl.mem_nhds he))).and
        ((hb.eventually (eventually_mem_set.mpr (j.open_source.mem_nhds hx))).and
          (hc.eventually ef.eventually_nhds)))
  obtain ⟨U,hs,ho,hm⟩ := mem_nhds_iff.mp h
  refine ⟨⟨U,ho,hm,fun _ h => (hs h).1,fun _ h => (hs h).2.1,f,hf,?_⟩⟩
  intro J hJ y hu h0
  obtain ⟨ht,_,hw,ef'⟩ := hs hu
  have hd := d.right_inv ht
  have hy' := d.map_target ht
  have hy0 : (D (d.symm y)).2 = 0 := by change (d _).2 = 0; rwa [hd]
  have hb : J.e (b y) = d.symm y :=
    J.e.apply_eq_iff_eq_symm_apply.mpr (sameInverse hJ ((D.old _ hy').mpr hy0.ge)).symm
  have hz' := plane (rev I) D C hy' hw hy0
  refine ⟨b y,hw,by rwa [hb],by rw [hb];exact hd,hz',?_⟩
  filter_upwards [ef',j.open_target.mem_nhds (j.map_source hw)] with t he' ht' hpos
  have ha := (C.old _ (j.map_target ht')).mpr
    (show 0 ≤ (j (j.symm t)).2 by rwa [j.right_inv ht'])
  exact (he' hpos).trans (congrArg D (sameOld hJ ha).symm)

end JointTopology.Cancellation.StepCompare.WallChange
namespace JointTopology.Cancellation.StepCompare.WallChange
open HandleData SurgeryData Set Filter Topology Surgery.Remark SmoothManifolds.ModelData Surgery.TraceCharts Surgery.TraceCharts.Prepared
open scoped ContDiff
universe u
set_option maxHeartbeats 600000
variable {n k q : ℕ} {W Y Z : Body.{u} n} {a : Wall k q → W.X}
  {A : Attachment W Y a} {B : Attachment W Z a}
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]


variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  (I : Identification A B) (C : Frame A E) (D : Frame B F)

lemma atWall {z : Wall k q} (h : A.old (a z) ∈ C.source) : (C (A.old (a z))).2 = 0 :=
  le_antisymm ((C.block _ h).mp ⟨wall z,((A.meet _ _).mpr ⟨z,rfl,rfl⟩).symm⟩)
    ((C.old _ h).mp (mem_range_self _))

lemma framedRepair (hZ : CompactSpace Z.X) {z : Wall k q}
    (hx : A.old (a z) ∈ C.source) (hy : I.e (A.old (a z)) ∈ D.source)
    (he : I.e (A.old (a z)) ∉ edge B) : ∃ V ∈ 𝓝 z, I.Repair V := by
  obtain ⟨R⟩ := region I C D hx hy (atWall C hx) he
  obtain ⟨χ,hχ,hb,hk,hw,hone⟩ := LocalExtension.cutoff isCompact_singleton R.opened
    (singleton_subset_iff.mpr R.center)
  let p := fun z => I.e (A.old (a z))
  let V := {z | p z ∈ D.source ∧ D (p z) ∈ R.U ∧ ∀ᶠ y in 𝓝 (D (p z)), χ y = 1}
  have hp : Continuous p := I.e.continuous.comp (A.oldEmb.continuous.comp A.foot.2.2.1.continuous)
  have ht := (D.toOpenPartialHomeomorph.continuousAt hy).tendsto.comp (hp.continuousAt (x := z)).tendsto
  refine ⟨V,?_,?_⟩
  · filter_upwards [hp.continuousAt.preimage_mem_nhds (D.open_source.mem_nhds hy),
      ht (R.opened.mem_nhds R.center),ht.eventually (hone _ rfl).eventually_nhds]
      with y h₁ h₂ h₃ using ⟨h₁,h₂,h₃⟩
  intro J hJ
  obtain ⟨c,hc⟩ := correct R.opened R.smooth (b := tr D C J.e.symm) hχ hb hk hw (by
    intro y hu hz
    obtain ⟨w,h₁,h₂,rfl,h₃,h₄⟩ := R.fits J hJ y (hw hu) hz
    exact getSides J C D h₁ h₂ h₃ h₄)
  obtain ⟨m⟩ := move D hZ R.sub c
  obtain ⟨M⟩ := update J R.sub R.away m
  have localTest (v : Wall k q) (h : J.e (A.old (a v)) ∈ D.source)
      (hu : D (J.e (A.old (a v))) ∈ R.U)
      (ho : (∀ᶠ y in 𝓝 (D (J.e (A.old (a v)))), χ y = 1) ∨ J.Good v) : M.J.Good v := by
    have eq : J.e (A.old (a v)) = B.old (J.old (a v)) := J.onOld _
    have hb : J.e (A.old (a v)) ∈ range B.block := by
      rw [(A.meet _ _).mpr ⟨v,rfl,rfl⟩,J.onBlock]
      exact mem_range_self _
    have hz := le_antisymm ((D.block _ h).mp hb) ((D.old _ h).mp ⟨_,eq.symm⟩)
    obtain ⟨w,hw,hw',ew,hz',hf⟩ := R.fits J hJ _ hu hz
    have ew' := J.e.injective (D.toOpenPartialHomeomorph.injOn hw' h ew)
    subst w
    exact updatedTest M hw h hz' R.smooth hχ hf (hc _ hz) ho
  refine ⟨M.J,M.same.trans hJ,?_,?_⟩
  · intro v hv
    by_cases hh : J.e (A.old (a v)) ∈ D.toOpenPartialHomeomorph.symm '' c.C
    · obtain ⟨y,hy,ey⟩ := hh
      have ht := R.sub (c.sub hy)
      apply localTest v _ _ (.inr hv)
      · rw [← ey]; exact D.toOpenPartialHomeomorph.map_target ht
      · rw [← ey]; exact (D.toOpenPartialHomeomorph.right_inv ht).symm ▸ c.sub hy
    exact offTest M R.sub hh hv
  · intro v hv
    have eq : J.e (A.old (a v)) = p v := sameOld hJ (mem_range_self _)
    apply localTest v
    · rw [eq];exact hv.1
    · rw [eq];exact hv.2.1
    · rw [eq];exact .inl hv.2.2

end JointTopology.Cancellation.StepCompare.WallChange
namespace JointTopology.Cancellation.StepCompare.WallChange
open HandleData SurgeryData Set Filter Topology Surgery.Remark SmoothManifolds.ModelData Surgery.TraceCharts Surgery.TraceCharts.Prepared
open scoped ContDiff
universe u
set_option maxHeartbeats 600000
variable {n k q : ℕ} {W Y Z : Body.{u} n} {a : Wall k q → W.X}
  {A : Attachment W Y a} {B : Attachment W Z a}
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]


lemma edgeFixed (I : Identification A B) (v : Rim k q) :
    I.e (A.block (wall (rim v))) = B.block (wall (rim v)) := by
  have h₁ := I.pos.trans_le I.small₁
  have h₂ := I.pos.trans_le I.small₂
  let p : angle A.rounding.radius := ⟨(0,0),⟨by simpa using h₁,by simpa using h₁⟩,Or.inl le_rfl⟩
  let b : angle B.rounding.radius := ⟨(0,0),⟨by simpa using h₂,by simpa using h₂⟩,Or.inl le_rfl⟩
  rw [← edgePoint A v p rfl,← edgePoint B v b rfl]
  exact I.align v p b ⟨by simpa [p] using I.pos,by simpa [p] using I.pos⟩ rfl

theorem repair (I : Identification A B) (hZ : CompactSpace Z.X)
    (z : Wall k q) (hz : ‖z.2.val‖ < 1) : ∃ V ∈ 𝓝 z, I.Repair V := by
  have hz' : A.old (a z) = A.block (wall z) := (A.meet _ _).mpr ⟨z,rfl,rfl⟩
  have he : I.e (A.old (a z)) ∉ edge B := by
    rintro ⟨v,hv⟩
    have eq := A.blockEmb.injective (I.e.injective
      ((edgeFixed I v).trans (hv.trans (congrArg I.e hz'))))
    have eq' : v.2.val = z.2.val := congrArg (fun p : Handle k q => p.2.val) eq
    exact hz.ne (eq' ▸ v.2.property)
  have hb : I.e (A.old (a z)) = B.block (I.block (wall z)) := by rw [hz',I.onBlock]
  obtain ⟨w,_,hw⟩ := (B.meet _ _).mp ((I.onOld _).symm.trans hb)
  rw [← hw] at hb
  have hi : ‖w.2.val‖ < 1 := lt_of_le_of_ne w.2.property
    (fun h => he ⟨(w.1,⟨w.2.val,h⟩),hb.symm⟩)
  have finish {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      (p : Nonempty (Signed A z E)) (b : Nonempty (Signed B w F)) :
      ∃ V ∈ 𝓝 z, I.Repair V := by
    obtain ⟨C,hC⟩ := frameOf p.some
    obtain ⟨D,hD⟩ := frameOf b.some
    exact framedRepair I C D hZ (by rwa [hz']) (by rwa [hb]) he
  rcases signedChart A z hz with p|p <;> rcases signedChart B w hi with b|b <;> exact finish p b

end JointTopology.Cancellation.StepCompare.WallChange

namespace JointTopology.Cancellation.StepCompare
universe u

theorem compareAligned : compareAlignedType.{u} := by
  intro d k q _ _ A M P₁ P₂ D E₁ E₂ _ N T₁ T₂ h₁ h₂ align
  obtain ⟨F,G,ρ,r,hr,hl,hb,hi,hf,hg,hF,hG,el,eb⟩ := align
  obtain ⟨I,ho,_⟩ := identifyPieces T₁.glue T₂.glue F G hf hg ρ hF hG r hr hl hb el eb
  exact compareLocal T₁ T₂ h₁ h₂ I (by rw [ho];exact hi) (WallChange.repair I E₂.compact)

end JointTopology.Cancellation.StepCompare

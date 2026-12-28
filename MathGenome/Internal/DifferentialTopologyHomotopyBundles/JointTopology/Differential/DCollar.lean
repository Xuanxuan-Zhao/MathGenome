import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DCollar
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DCoordinates
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.Handles
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch06.Collar
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.SubmanifoldRestrictions

noncomputable section
namespace JointTopology.DCollar
open HandleData CollarContracts SmoothManifolds BoundaryOrientationData
  BoundaryData CollarData Filter Topology Set
universe u v

theorem allDimensions : allDimensionsType.{u} := fun W => Collars.collar_exists W.smooth

variable {n d : ℕ} {s : Set (Euclidean d)} {x : s}

private theorem push {X : Type u} [TopologicalSpace X] {m : ℕ}
    {i : X → Euclidean n} {j : X → Euclidean m} {f : s → X}
    (hf : ContinuousAt f x) (hi : ambient i s f x)
    (h : LocalCoordinateExtension (⊤ : ℕ∞) i j (f x)) : ambient j s f x := by
  obtain ⟨V,hV,hv,g,hg,eg⟩ := hi
  obtain ⟨U,hU,hx,F,hF,eF⟩ := h
  refine ⟨_, hg.continuousOn.isOpen_inter_preimage hV hU, ⟨hv, ?_⟩,
    F ∘ g, hF.comp_inter hg, ?_⟩
  · change g x.val ∈ U
    rw [show g x.val = i (f x) from eg.eq_of_nhds]
    exact hx
  · exact (eg.fun_comp F).trans (eF.comp_tendsto hf)

private theorem fromChart {X : Type u} [TopologicalSpace X] {a : ModelKind}
    (S : Manifold n a X) {f : s → X} (hf : ContinuousAt f x)
    {c : ModelChart n a X} (hc : c ∈ S.smoothStructure.val) (hx : f x ∈ c.source)
    (h : ambient (fun y => (c y).val) s f x) : charts S s f x := by
  refine ⟨hf, fun b hb hy => push hf h ?_⟩
  exact chartContDiffAt_of_compatible (S.smoothStructure.property.1.2 c hc b hb) hx hy

private theorem splitCoord {W : Body.{u} (n+1)}
    {B : Manifold n .euclidean (boundary W.smooth)} (hb : IsNaturalBoundary W.smooth B)
    {f : s → CollarSource W.smooth} (hf : ContinuousAt f x)
    {e : ModelChart (n+1) W.kind W.X} (he : e ∈ W.smooth.smoothStructure.val)
    (hx : (f x).1.val ∈ e.source) :
    ambient (collarCoordinates e) s f x ↔ pair (charts B) (ambient Subtype.val) s f x := by
  obtain ⟨b,hm,hs,_,hcoord⟩ := hb.2 e he ⟨(f x).1,hx⟩
  have hp : (f x).1 ∈ b.source := by rw [hs]; exact hx
  have heq : (collarCoordinates e ∘ f) =ᶠ[𝓝 x]
      fun y => Fin.snoc (b (f y).1).val (f y).2.val := by
    filter_upwards [hf.fst.eventually (b.open_source.eventually_mem hp)] with y hy
    change Fin.snoc (α := fun _ : Fin (n+1) => ℝ) (fun i : Fin n => (e (f y).1.val).val i.castSucc) _ = _
    rw [show (b (f y).1).val = _ from funext (hcoord _ hy)]
  constructor
  · rintro ⟨V,hV,hv,g,hg,eg⟩
    have eq := eg.trans heq
    refine ⟨fromChart B hf.fst hm hp ⟨V,hV,hv,fun z i => g z i.castSucc, ?_, ?_⟩,
      V,hV,hv,fun z => g z (Fin.last n), contDiffOn_pi.mp hg _, ?_⟩
    · exact contDiffOn_pi.mpr fun i => contDiffOn_pi.mp hg i.castSucc
    · filter_upwards [eq] with y hy
      funext i
      exact (congrFun hy i.castSucc).trans (Fin.snoc_castSucc ..)
    · filter_upwards [eq] with y hy
      exact (congrFun hy (Fin.last n)).trans (Fin.snoc_last ..)
  · rintro ⟨h,U,hU,hu,k,hk,ek⟩
    obtain ⟨V,hV,hv,g,hg,eg⟩ := h.2 b hm hp
    refine ⟨V ∩ U, hV.inter hU, ⟨hv,hu⟩,
      fun z => Fin.snoc (α := fun _ : Fin (n+1) => ℝ) (g z) (k z), contDiffOn_pi.mpr ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [Fin.snoc_last] using hk.mono (inter_subset_right (s := V))
      · simpa only [Fin.snoc_castSucc] using (contDiffOn_pi.mp hg j).mono (inter_subset_left (t := U))
    · apply EventuallyEq.trans _ heq.symm
      filter_upwards [eg,ek] with y hy hz
      exact congrArg₂ (fun (a : Euclidean n) (t : ℝ) => Fin.snoc (α := fun _ : Fin (n+1) => ℝ) a t) hy hz

private theorem timeContinuous {w : ℝ} {f : s → Ico (0 : ℝ) w}
    (h : ambient Subtype.val s f x) : ContinuousAt f x := by
  obtain ⟨V,hV,hv,g,hg,eg⟩ := h
  exact IsInducing.subtypeVal.continuousAt_iff.mpr
    (((hg.contDiffAt (hV.mem_nhds hv)).continuousAt.comp continuous_subtype_val.continuousAt).congr eg)

variable {W : Body.{u} (n+1)} {B : Manifold n .euclidean (boundary W.smooth)}

private def convertCollar (C : SmoothCollar W.smooth) (hb : IsNaturalBoundary W.smooth B) :
    Collar B W Subtype.val where
  width := 1
  pos := zero_lt_one
  j := Subtype.val ∘ C.toHomeomorph
  base := C.zero_section
  inward := by
    intro p
    constructor
    · intro h
      let q : boundary W.smooth := ⟨(C.toHomeomorph p).val,h⟩
      have eq : p = (q,timeZero) := C.toHomeomorph.injective (Subtype.ext (C.zero_section q).symm)
      exact congrArg (fun z : CollarSource W.smooth => z.2.val) eq
    · intro h
      have eq : p = (p.1,timeZero) := Prod.ext rfl (Subtype.ext h)
      change (C.toHomeomorph p).val ∈ _
      rw [eq, C.zero_section]
      exact p.1.property
  product := by
    have ho := C.isOpen_neighborhood.isOpenEmbedding_subtypeVal.comp C.toHomeomorph.isOpenEmbedding
    refine ⟨ho, ?_⟩
    intro z d s f x _
    obtain ⟨e,he,hx⟩ := W.smooth.smoothStructure.property.1.1 (f x).1.val
    constructor
    · intro h
      have hf : ContinuousAt f x := h.1.1.prodMk_nhds (timeContinuous h.2)
      refine ⟨ho.continuous.continuousAt.comp hf, ?_⟩
      intro b hm hp
      have hh := push hf ((splitCoord hb hf he hx).mpr h) (C.smooth_forward e b he hm _ hx hp)
      exact hh
    · intro h
      have hf : ContinuousAt f x := ho.isInducing.continuousAt_iff.mpr h.1
      obtain ⟨b,hm,hp⟩ := W.smooth.smoothStructure.property.1.1 (C.toHomeomorph (f x)).val
      apply (splitCoord hb hf he hx).mp
      have hi := C.smooth_inverse b e hm he (C.toHomeomorph (f x)) hp
        (by rw [C.toHomeomorph.symm_apply_apply]; exact hx)
      have hh := push (C.toHomeomorph.continuous.continuousAt.comp hf) (h.2 b hm hp) hi
      simpa only [ambient, Function.comp_def, Homeomorph.symm_apply_apply] using hh

theorem full : fullType.{u} := by
  intro n W
  obtain ⟨B,h,_⟩ := DCoordinates.boundary.{u,u} W.smooth
  obtain ⟨C⟩ := allDimensions W
  exact ⟨B,h,convertCollar C h,rfl⟩

private theorem embeddingPlots {X : Body.{u} n} {i : X.X → boundary W.smooth}
    (hi : IsSmoothEmbedding X.smooth B i) (ho : IsOpen (range i)) :
    openProduct (charts X.smooth) (charts B) i := by
  obtain ⟨e,he⟩ := hi.2.2.2
  have hop : IsOpenEmbedding i := by
    rw [show i = Subtype.val ∘ e from (funext he).symm]
    exact ho.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding
  refine ⟨hop, ?_⟩
  intro z d s f x _
  constructor
  · intro h
    obtain ⟨c,hc,hx⟩ := X.smooth.smoothStructure.property.1.1 (f x)
    refine ⟨hop.continuous.continuousAt.comp h.1, ?_⟩
    intro b hb hy
    have hh := push h.1 (h.2 c hc hx) ((hi.1 (f x)).2 c hc b hb hx hy)
    exact hh
  · intro h
    obtain ⟨b,hb,hy⟩ := B.smoothStructure.property.1.1 (i (f x))
    have hf : ContinuousAt f x := hop.isInducing.continuousAt_iff.mpr h.1
    refine ⟨hf, ?_⟩
    intro c hc hx
    apply push hf (i := fun y => (b (i y)).val) (h.2 b hb hy)
    exact SubmanifoldRestrictions.immersion_coordinate_recovery X.smooth B i
      hi.1 hi.2.2.1 (f x) c b hc hb hx hy

theorem restrict : restrictType.{u} := by
  intro n W B J X f hi ho
  have h := embeddingPlots hi ho
  let g := Prod.map f (id : Ico (0 : ℝ) J.width → _)
  let K : Collar X.smooth W (Subtype.val ∘ f) := {
    width := J.width
    pos := J.pos
    j := J.j ∘ g
    base := fun x => J.base (f x)
    inward := fun p => J.inward (g p)
    product := by
      refine ⟨J.product.1.comp (h.1.prodMap IsOpenEmbedding.id), ?_⟩
      intro z d s p x _
      exact (and_congr_left' (h.2 _ d s (Prod.fst ∘ p) x rfl)).trans
        (J.product.2 _ d s (g ∘ p) x rfl) }
  refine ⟨K,rfl,?_,?_⟩
  · ext y
    constructor
    · rintro ⟨⟨a,t⟩,rfl⟩
      exact ⟨(f a,t),⟨⟨a,rfl⟩,mem_univ _⟩,rfl⟩
    · rintro ⟨⟨a,t⟩,⟨⟨b,rfl⟩,_⟩,rfl⟩
      exact ⟨(b,t),rfl⟩
  · intro p q hq
    exact congrArg (fun t => J.j (f p.1,t)) (Subtype.ext hq.symm)

theorem disjoint : disjointType.{u} := by
  intro n W A B F G h
  obtain ⟨C⟩ := allDimensions W
  obtain ⟨J,hJ,rJ,_⟩ := restrict (convertCollar C F.induced) A.toBody F.incl
    F.embedding F.components.isOpen
  obtain ⟨K,hK,rK,_⟩ := restrict (convertCollar C G.induced) B.toBody G.incl
    G.embedding G.components.isOpen
  refine ⟨J,K,hJ,hK,?_⟩
  rw [rJ,rK]
  apply Set.disjoint_left.mpr
  rintro _ ⟨p,hp,rfl⟩ ⟨q,hq,eq⟩
  have he : q = p := C.toHomeomorph.injective (Subtype.ext eq)
  subst q
  exact Set.disjoint_left.mp h hp.1 hq.1

private theorem timePlots {w r : ℝ} {a : ℝ} (ha : 0 < a)
    (g : Ico (0 : ℝ) w → Ico (0 : ℝ) r) (hg : ∀ t, (g t).val = a * t.val) :
    openProduct (ambient Subtype.val) (ambient Subtype.val) g := by
  constructor
  · have he : IsEmbedding g := by
      have ht := ((Homeomorph.mulLeft₀ a ha.ne').isEmbedding.comp
        (IsEmbedding.subtypeVal (p := fun t => t ∈ Ico (0 : ℝ) w)))
      have eq : (Subtype.val ∘ g) = (Homeomorph.mulLeft₀ a ha.ne') ∘ Subtype.val :=
        funext hg
      have hh : IsEmbedding (Subtype.val ∘ g) := eq.symm ▸ ht
      exact IsEmbedding.of_comp (IsInducing.subtypeVal.continuous_iff.mpr hh.continuous)
        continuous_subtype_val hh
    refine ⟨he, ?_⟩
    have eq : range g = Subtype.val ⁻¹' Iio (a * w) := by
      ext t
      constructor
      · rintro ⟨x,rfl⟩
        change (g x).val < _
        rw [hg]
        exact mul_lt_mul_of_pos_left x.property.2 ha
      · intro ht
        refine ⟨⟨t.val / a, div_nonneg t.property.1 ha.le, (div_lt_iff₀ ha).mpr ?_⟩, ?_⟩
        · rw [mul_comm]; exact ht
        · apply Subtype.ext
          rw [hg]
          exact mul_div_cancel₀ _ ha.ne'
    rw [eq]
    exact isOpen_Iio.preimage continuous_subtype_val
  · intro z d s f x _
    constructor
    · rintro ⟨V,hV,hv,F,hF,eF⟩
      refine ⟨V,hV,hv,fun y => a * F y, contDiffOn_const.mul hF, ?_⟩
      filter_upwards [eF] with y hy
      exact (congrArg (a * ·) hy).trans (hg _).symm
    · rintro ⟨V,hV,hv,F,hF,eF⟩
      refine ⟨V,hV,hv,fun y => F y / a, hF.div_const a, ?_⟩
      filter_upwards [eF] with y hy
      change F y.val = (g (f y)).val at hy
      change F y.val / a = (f y).val
      rw [hy,hg,mul_div_cancel_left₀ _ ha.ne']

theorem scale : scaleType.{u} := by
  intro n W X i J e a he ha hle
  let g : Ico (0 : ℝ) e → Ico (0 : ℝ) J.width := fun t =>
    ⟨a * t.val, mul_nonneg ha.le t.property.1,
      (mul_lt_mul_of_pos_left t.property.2 ha).trans_le hle⟩
  have h := timePlots ha g (fun _ => rfl)
  let k := Prod.map (id : X.X → X.X) g
  let K : Collar X.smooth W i := {
    width := e
    pos := he
    j := J.j ∘ k
    base := by
      intro x
      have eq : g ⟨0, le_rfl, he⟩ = ⟨0,le_rfl,J.pos⟩ := Subtype.ext (mul_zero a)
      change J.j (x, g _) = _
      rw [eq,J.base]
    inward := by
      intro p
      exact (J.inward (k p)).trans (mul_eq_zero.trans (or_iff_right ha.ne'))
    product := by
      refine ⟨J.product.1.comp (IsOpenEmbedding.id.prodMap h.1), ?_⟩
      intro z d s p x _
      exact (and_congr_right' (h.2 _ d s (Prod.snd ∘ p) x rfl)).trans
        (J.product.2 _ d s (k ∘ p) x rfl) }
  exact ⟨K,rfl,fun p => ⟨g p.2,rfl,rfl⟩⟩

variable {X Y : Body.{u} n} {i : X.X → W.X} {j : Y.X → W.X}

private theorem compactBase [CompactSpace X.X] (J : Collar X.smooth W i) :
    IsCompact (range i) := by
  apply isCompact_range
  rw [show i = fun x => J.j (x, ⟨0,le_rfl,J.pos⟩) from (funext J.base).symm]
  exact J.product.1.continuous.comp (continuous_id.prodMk continuous_const)

/-- Uniformly shorten a given collar into any specified open neighborhood. -/
theorem shorten [CompactSpace X.X] (J : Collar X.smooth W i)
    {U : Set W.X} (hU : IsOpen U) (hi : range i ⊆ U) :
    ∃ b : ℝ, 0 < b ∧ ∀ e : ℝ, 0 < e → e ≤ b →
      ∃ K : Collar X.smooth W i, K.width = e ∧ range K.j ⊆ U ∧
        ∀ p, ∃ q : Ico (0 : ℝ) J.width, q.val = p.2.val ∧ K.j p = J.j (p.1,q) := by
  let z : Ico (0 : ℝ) J.width := ⟨0,le_rfl,J.pos⟩
  have hsub : (univ : Set X.X) ×ˢ {z} ⊆ J.j ⁻¹' U := by
    rintro ⟨x,t⟩ ⟨_,ht⟩
    change t = z at ht
    subst t
    exact hi ⟨x,(J.base x).symm⟩
  obtain ⟨A,V,_,hV,hA,hz,h⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
    (hU.preimage J.product.1.continuous) hsub
  obtain ⟨T,hT,rfl⟩ := isOpen_induced_iff.mp hV
  have ht : (0 : ℝ) ∈ T := hz (mem_singleton z)
  obtain ⟨b,hb,hbt⟩ : ∃ b, 0 < b ∧ Ico 0 b ⊆ T :=
    exists_Ico_subset_of_mem_nhds (hT.mem_nhds ht) ⟨J.width,J.pos⟩
  refine ⟨min b J.width,lt_min hb J.pos,?_⟩
  intro e he hle
  obtain ⟨K,hK,hg⟩ := scale J e 1 he zero_lt_one (by simpa using (le_min_iff.mp hle).2)
  simp only [one_mul] at hg
  refine ⟨K,hK,?_,hg⟩
  rintro _ ⟨p,rfl⟩
  obtain ⟨q,hq,eq⟩ := hg p
  rw [eq]
  apply h (a := (p.1,q))
  refine ⟨hA (mem_univ _),hbt ⟨q.property.1,?_⟩⟩
  rw [hq]
  exact p.2.property.2.trans_le (hK.le.trans (le_min_iff.mp hle).1)

/-- Disjoint strips of common width for two previously chosen collars. -/
theorem disjointStrips [CompactSpace X.X] [CompactSpace Y.X]
    (J : Collar X.smooth W i) (K : Collar Y.smooth W j) (hd : Disjoint (range i) (range j)) :
    ∃ e : ℝ, 0 < e ∧ Disjoint (J.j '' {p | p.2.val < e}) (K.j '' {p | p.2.val < e}) := by
  let _ := W.smooth.topologicalManifold.hausdorff
  obtain ⟨U,V,hU,hV,hi,hj,huv⟩ :=
    SeparatedNhds.of_isCompact_isCompact (compactBase J) (compactBase K) hd
  obtain ⟨b,hb,h⟩ := shorten J hU hi
  obtain ⟨c,hc,k⟩ := shorten K hV hj
  have aux : ∀ {Z : Body.{u} n} {l : Z.X → W.X} {T : Set W.X}
      (L R : Collar Z.smooth W l), range R.j ⊆ T →
      (∀ p, ∃ q : Ico (0 : ℝ) L.width, q.val = p.2.val ∧ R.j p = L.j (p.1,q)) →
      L.j '' {p | p.2.val < R.width} ⊆ T := by
    intro Z l T L R hs hr
    rintro _ ⟨⟨x,t⟩,ht,rfl⟩
    obtain ⟨q,hq,eq⟩ := hr (x,⟨t.val,t.property.1,ht⟩)
    rw [show q = t from Subtype.ext hq] at eq
    exact hs ⟨_,eq⟩
  have hp := lt_min hb hc
  obtain ⟨L,hl,hs,hr⟩ := h _ hp (min_le_left _ _)
  obtain ⟨R,hR,ht,hu⟩ := k _ hp (min_le_right _ _)
  refine ⟨_,hp,huv.mono ?_ ?_⟩
  · rw [← hl]; exact aux J L hs hr
  · rw [← hR]; exact aux K R ht hu

end JointTopology.DCollar

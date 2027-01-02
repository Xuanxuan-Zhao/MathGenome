import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleCollarProducts
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SQuadraticTrace
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C3_7
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.BoundaryRegularLevels

noncomputable section
namespace IndexGeometry.TOP08.HandleBlockGeometry.Widen
open JointTopology HandleData SurgeryData Topology Set Filter Quadratic
open scoped unitInterval ContDiff
open Classical
variable {d k q m : ℕ}

theorem extension (N : Body.{0} d) (c : CompactSpace N.X) : Nonempty (Extension N) := by
  cases d with
  | zero =>
    have h : boundary N.smooth = ∅ := SmoothManifolds.intrinsicBoundary_zero _
    exact ⟨⟨⟨N,c,h⟩,id,IsEmbedding.id,fun _ _ _ _ _ _ => Iff.rfl,by simp⟩⟩
  | succ n =>
    obtain ⟨R,hR⟩ := SmoothManifolds.BoundaryRegularLevels.natural_boundary_exists N.smooth
    obtain ⟨D⟩ := RegularSlab.doubleExists (W := N) hR c
    letI : T2Space D.Y := D.R.topologicalManifold.hausdorff
    have cov : range D.i ∪ range D.j = univ := eq_univ_of_forall D.cover
    have compact : CompactSpace D.Y := isCompact_univ_iff.mp
      (cov ▸ (isCompact_range D.emb.continuous).union (isCompact_range D.other.continuous))
    have im : D.i '' (boundary N.smooth)ᶜ = (range D.j)ᶜ := by
      ext y
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact fun h => hx ((D.common x).mp h)
      · intro h
        obtain ⟨x,rfl⟩ := (D.cover y).resolve_right h
        exact ⟨x,fun hx => h ((D.common x).mpr hx),rfl⟩
    exact ⟨⟨⟨⟨D.Y,.halfSpace,D.R⟩,compact,D.empty⟩,D.i,D.emb,D.plots,
      im.symm ▸ (isCompact_range D.other.continuous).isClosed.isOpen_compl⟩⟩

theorem neighborhoods {X : Type} [TopologicalSpace X] [NormalSpace X]
    (K : Fin m → Set X) (cl : ∀ i, IsClosed (K i))
    (dis : Pairwise fun i j => Disjoint (K i) (K j)) :
    ∃ U : Fin m → Set X, (∀ i, IsOpen (U i) ∧ K i ⊆ U i) ∧
      Pairwise fun i j => Disjoint (U i) (U j) := by
  have sep (i : Fin m) : SeparatedNhds (K i) (⋃ j : {j // j ≠ i}, K j.val) := by
    apply normal_separation (cl i) (isClosed_iUnion_of_finite (fun j : {j // j ≠ i} => cl j.val))
    exact disjoint_iUnion_right.mpr fun j => dis j.property.symm
  unfold SeparatedNhds at sep
  choose U V hu hv ku kv apart using sep
  refine ⟨fun i => U i ∩ ⋂ j : {j // j ≠ i}, V j.val,?_,?_⟩
  · intro i
    refine ⟨(hu i).inter (isOpen_iInter_of_finite fun j => hv j.val),
      subset_inter (ku i) (subset_iInter fun j => ?_)⟩
    exact (subset_iUnion (fun t : {t // t ≠ j.val} => K t.val) ⟨i,j.property.symm⟩).trans (kv _)
  · intro i j h
    exact (apart i).mono inter_subset_left
      (inter_subset_right.trans (iInter_subset (fun t : {t // t ≠ j} => V t.val) ⟨i,h⟩))

abbrev bandTests (k q : ℕ) : Plots (Rim k q × I) :=
  ambient (fun p => (p.1.1.val,p.1.2.val,p.2.val))

structure BandData (N : Body.{0} d) (a : Wall k q → N.X) (U : Set N.X) where
  b : Rim k q × I → N.X
  emb : IsEmbedding b
  smooth : ∀ z, matchesAt (bandTests k q) (charts N.smooth) b z
  base : ∀ x, b (x,0) = a (rim x)
  meets : ∀ z, b z ∈ range a ↔ z.2 = 0
  small : range b ⊆ U
  edge : frontier (range a ∪ range b) = range (fun x => b (x,1))

variable {L : Closed.{0} d} {a : Framing L k q}
namespace Signed
variable (B : Quadratic.Band a 1)

theorem side (p : B.Strip) : B.signed p ∈ range a.a ↔ p.2.val ≤ 0 := by
  have norm : ‖(B.wide p).2.val‖ = scale 1 p.2.val := B.norm_expand _
  constructor
  · rintro ⟨w,h⟩
    have e := B.full.1.injective ((B.agree w).trans h)
    have hle : ‖(B.wide p).2.val‖ ≤ 1 := by rw [← e]; exact w.2.property
    rw [norm] at hle
    by_contra! hn
    have lt := scale_strict B.hb (by norm_num : (0:ℝ) < 1 + 0) hn
    rw [scale_zero B.hb] at lt
    exact lt.not_ge hle
  · intro h
    have hle : ‖(B.wide p).2.val‖ ≤ 1 := by
      rw [norm]
      apply le_trans _ (scale_zero B.hb).le
      exact h.eq_or_lt.elim (fun e => by rw [e]) fun lt => (scale_strict B.hb (B.pos _) lt).le
    exact ⟨((B.wide p).1,⟨_,hle⟩),(B.agree _).symm⟩

def value (p : B.Strip) : ℝ := p.2.val

theorem height_open : IsOpenMap (value B) :=
  isOpen_Ioo.isOpenMap_subtype_val.comp isOpenMap_snd

variable {r : ℝ} (hr : r ∈ Ioo 0 B.width)
def cut (hr : r ∈ Ioo 0 B.width) (p : Rim k q × I) : B.Strip :=
  (p.1,⟨r*p.2.val,by
    exact ⟨(neg_lt_zero.mpr B.hw).trans_le (mul_nonneg hr.1.le p.2.property.1),
      (mul_le_of_le_one_right hr.1.le p.2.property.2).trans_lt hr.2⟩⟩)

theorem cut_embedding : IsEmbedding (cut B hr) := by
  have co : Continuous (cut B hr) := by unfold cut; fun_prop
  have inj : Function.Injective (cut B hr) := by
    intro p z h
    have e : r*p.2.val = r*z.2.val := congrArg (value B) h
    exact Prod.ext (show (cut B hr p).1 = (cut B hr z).1 from congrArg Prod.fst h) (Subtype.ext (mul_left_cancel₀ hr.1.ne' e))
  letI : CompactSpace (Sphere k) := isCompact_iff_compactSpace.mp
    (by simpa [Metric.sphere] using! isCompact_sphere (0 : V k) 1)
  letI : CompactSpace (Sphere q) := isCompact_iff_compactSpace.mp
    (by simpa [Metric.sphere] using! isCompact_sphere (0 : V q) 1)
  exact (co.isClosedEmbedding inj).isEmbedding

theorem cut_smooth (z) :
    matchesAt (bandTests k q) (charts L.smooth) (B.signed ∘ cut B hr) z := by
  intro n s f x _
  rw [Function.comp_assoc,← B.signed_matches _ n s (cut B hr ∘ f) x rfl]
  let E := V k × V q × ℝ
  let mul : E → (V k × V q) × ℝ := fun p => ((p.1,p.2.1),r*p.2.2)
  let inv : (V k × V q) × ℝ → E := fun p => (p.1.1,p.1.2,p.2/r)
  have cm : ContDiff ℝ ∞ mul := by unfold mul E; fun_prop
  have ci : ContDiff ℝ ∞ inv := by unfold inv E; fun_prop
  constructor
  · intro h
    exact Surgery.Radial.ambient_comp h isOpen_univ (mem_univ _) cm.contDiffOn
  · intro h
    have hi := Surgery.Radial.ambient_comp h isOpen_univ (mem_univ _) ci.contDiffOn
    have e : inv ∘ (fun p : B.Strip => (QuadraticData.dirs p.1,p.2.val)) ∘ cut B hr =
        fun p => (p.1.1.val,p.1.2.val,p.2.val) := by
      funext p
      simp [inv,QuadraticData.dirs,cut,hr.1.ne']
    change ambient (inv ∘ (fun p : B.Strip => (QuadraticData.dirs p.1,p.2.val)) ∘ cut B hr) s f x at hi
    rw [e] at hi
    exact hi

theorem cut_range (hr : r ∈ Ioo 0 B.width) :
    range (cut B hr) = {p : B.Strip | p.2.val ∈ Icc 0 r} := by
  ext p
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨mul_nonneg hr.1.le z.2.property.1,mul_le_of_le_one_right hr.1.le z.2.property.2⟩
  · rintro ⟨hl,hu⟩
    exact ⟨(p.1,⟨p.2.val/r,div_nonneg hl hr.1.le,(div_le_one hr.1).mpr hu⟩),
      Prod.ext rfl (Subtype.ext (mul_div_cancel₀ _ hr.1.ne'))⟩

theorem frontier_test (hr : r ∈ Ioo 0 B.width) (p : B.Strip) :
    B.signed p ∈ frontier (range a.a ∪ range (B.signed ∘ cut B hr)) ↔ p.2.val = r := by
  have e : B.signed ⁻¹' (range a.a ∪ range (B.signed ∘ cut B hr)) =
      value B ⁻¹' Iic r := by
    ext z
    rw [mem_preimage,mem_union,side,range_comp,B.signed_open.injective.mem_set_image,cut_range]
    change z.2.val ≤ 0 ∨ 0 ≤ z.2.val ∧ z.2.val ≤ r ↔ z.2.val ≤ r
    have := hr.1
    grind
  change p ∈ B.signed ⁻¹' frontier _ ↔ _
  rw [B.signed_open.isOpenMap.preimage_frontier_eq_frontier_preimage B.signed_open.continuous,
    e,← (height_open B).preimage_frontier_eq_frontier_preimage
      (show Continuous (value B) from continuous_subtype_val.comp continuous_snd),frontier_Iic]
  rfl

attribute [local instance] Surgery.Radial.sphereCompact Surgery.Radial.ballCompact
theorem edge (hr : r ∈ Ioo 0 B.width) :
    frontier (range a.a ∪ range (B.signed ∘ cut B hr)) =
      range (fun x => B.signed (cut B hr (x,1))) := by
  letI : T2Space L.X := L.smooth.topologicalManifold.hausdorff
  have cl : IsClosed (range a.a ∪ range (B.signed ∘ cut B hr)) :=
    (isCompact_range a.emb.continuous).isClosed.union
      (isCompact_range (B.signed_open.continuous.comp (cut_embedding B hr).continuous)).isClosed
  ext x
  constructor
  · intro hx
    have ex : x ∈ range B.signed := by
      rcases cl.closure_subset hx.1 with ⟨w,rfl⟩|⟨z,rfl⟩
      · have ne : ¬ ‖w.2.val‖ < 1 := by
          intro lt
          exact hx.2 (mem_interior_iff_mem_nhds.mpr
            (mem_of_superset ((openImage a).mem_nhds ⟨w,lt,rfl⟩)
              ((image_subset_range _ _).trans subset_union_left)))
        let v : Sphere q := ⟨w.2.val,le_antisymm w.2.property (not_lt.mp ne)⟩
        exact ⟨((w.1,v),⟨0,neg_lt_zero.mpr B.hw,B.hw⟩),B.center _ rfl⟩
      · exact ⟨cut B hr z,rfl⟩
    obtain ⟨p,rfl⟩ := ex
    have he := (frontier_test B hr p).mp hx
    exact ⟨p.1,congrArg B.signed (Prod.ext rfl (Subtype.ext (by simp [cut,he])))⟩
  · rintro ⟨z,rfl⟩
    exact (frontier_test B hr _).mpr (by simp [cut])

theorem within_open (U : Set L.X) (op : IsOpen U) (ha : range a.a ⊆ U)
    (B : Quadratic.Band a 1) : Nonempty (BandData L.toBody a.a U) := by
  let t : Ioo (-B.width) B.width := ⟨0,neg_lt_zero.mpr B.hw,B.hw⟩
  obtain ⟨W,Z,_,oz,hw,hz,h⟩ := generalized_tube_lemma
    (isCompact_univ (X := Rim k q)) (isCompact_singleton (x := t))
    (op.preimage B.signed_open.continuous) (by
      rintro ⟨p,s⟩ ⟨_,hs⟩
      change s = t at hs
      subst s
      exact ha ⟨_,(B.center (p,t) rfl).symm⟩)
  have ov := isOpen_Ioo.isOpenMap_subtype_val _ oz
  obtain ⟨ε,hε,sub⟩ := Metric.isOpen_iff.mp ov 0 ⟨t,hz (mem_singleton _),rfl⟩
  obtain ⟨r,hr,hu⟩ := exists_between (lt_min hε B.hw)
  have sm : r ∈ Ioo 0 B.width := ⟨hr,(lt_min_iff.mp hu).2⟩
  refine ⟨⟨B.signed ∘ cut B sm,B.signed_open.isEmbedding.comp (cut_embedding B sm),
    cut_smooth B sm,fun x => B.center _ (by simp [cut]),?_,?_,edge B sm⟩⟩
  · intro p
    rw [Function.comp_apply,side]
    change r * p.2.val ≤ 0 ↔ p.2 = 0
    constructor
    · intro le
      exact Subtype.ext (show p.2.val = 0 from le_antisymm
        (nonpos_of_mul_nonpos_right le hr) p.2.property.1)
    · intro ht
      simp [ht]
  · rintro _ ⟨p,rfl⟩
    apply h
    refine ⟨hw (mem_univ _),?_⟩
    have hp : (cut B sm p).2.val ∈ Icc 0 r :=
      (congrArg (fun V => cut B sm p ∈ V) (cut_range B sm)).mp (mem_range_self _)
    have hm : (cut B sm p).2.val ∈ Metric.ball (0:ℝ) ε := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hp.1]
      exact hp.2.trans_lt (lt_min_iff.mp hu).1
    obtain ⟨s,hs,he⟩ := sub hm
    exact (Subtype.ext he : s = (cut B sm p).2) ▸ hs
end Signed

attribute [local instance] Surgery.Radial.sphereCompact Surgery.Radial.ballCompact

theorem closed_band (a : Framing L k q) (U : Set L.X) (op : IsOpen U) (ha : range a.a ⊆ U) :
    Nonempty (BandData L.toBody a.a U) := by
  by_cases hq : 0 < q
  · obtain ⟨B⟩ := band_exists a (show (0:ℝ) < 1 from zero_lt_one) hq
    exact Signed.within_open U op ha B
  have hq0 : q = 0 := by omega
  subst q
  have none (v : Sphere 0) : False := by
    have h := v.property
    rw [Subsingleton.elim v.val 0,norm_zero] at h
    exact zero_ne_one h
  letI : IsEmpty (Rim k 0) := ⟨fun p => none p.2⟩
  let b : Rim k 0 × I → L.X := isEmptyElim
  letI : T2Space L.X := L.smooth.topologicalManifold.hausdorff
  have emb : IsEmbedding b :=
    (continuous_of_discreteTopology (f := b)).isClosedEmbedding
      (fun x => isEmptyElim x) |>.isEmbedding
  have cl : IsClopen (range a.a) := by
    refine ⟨(isCompact_range a.emb.continuous).isClosed,?_⟩
    have he : range a.a = a.a '' {z | ‖z.2.val‖ < 1} := by
      have : {z : Wall k 0 | ‖z.2.val‖ < 1} = univ :=
        eq_univ_of_forall fun x => by
          change ‖x.2.val‖ < 1
          rw [Subsingleton.elim x.2.val 0,norm_zero]; norm_num
      rw [this,image_univ]
    rw [he]; exact openImage a
  refine ⟨⟨b,emb,fun z => isEmptyElim z,fun x => isEmptyElim x,
    fun z => isEmptyElim z,?_,?_⟩⟩
  · rintro _ ⟨z,_⟩; exact isEmptyElim z
  · rw [Set.range_eq_empty b,union_empty,cl.frontier_eq,Set.range_eq_empty]

namespace Extension
variable {N : Body.{0} d} (J : Extension N)

theorem open_image (U : Set N.X) (op : IsOpen U) (h : Disjoint U (boundary N.smooth)) :
    IsOpen (J.j '' U) := by
  obtain ⟨V,hv,e⟩ := J.emb.isInducing.isOpen_iff.mp op
  have eq : J.j '' U = V ∩ J.j '' (boundary N.smooth)ᶜ := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨show y ∈ J.j ⁻¹' V by rwa [e],y,disjoint_left.mp h hy,rfl⟩
    · rintro ⟨hx,y,_,rfl⟩
      exact ⟨y,by rw [← e]; exact hx,rfl⟩
  rw [eq]
  exact hv.inter J.inside

theorem frontier (U : Set N.X) (cl : IsClosed U) (h : Disjoint U (boundary N.smooth))
    (ci : IsClosed (J.j '' U)) :
    _root_.frontier U = J.j ⁻¹' _root_.frontier (J.j '' U) := by
  have he : interior U = J.j ⁻¹' interior (J.j '' U) := by
    apply Subset.antisymm
    · intro x hx
      exact interior_maximal (image_mono interior_subset)
        (J.open_image _ isOpen_interior (h.mono_left interior_subset)) (mem_image_of_mem J.j hx)
    · apply interior_maximal _ (isOpen_interior.preimage J.emb.continuous)
      exact (preimage_mono interior_subset).trans (J.emb.injective.preimage_image U).subset
  rw [_root_.frontier,_root_.frontier,cl.closure_eq,ci.closure_eq,preimage_sdiff,
    J.emb.injective.preimage_image,he]

theorem band (dim : k+q = d+1) (f : Wall k q → N.X)
    (ef : IsEmbedding f) (sf : ∀ p, matchesAt (wallPlots k q) (charts N.smooth) f p)
    (U : Set N.X) (op : IsOpen U) (hu : Disjoint U (boundary N.smooth)) (hf : range f ⊆ U)
    (J : Extension N) : Nonempty (BandData N f U) := by
  let a : Framing J.L k q := ⟨dim,J.j ∘ f,J.emb.comp ef,fun z n s g x hx =>
    (sf z n s g x hx).trans (J.smooth _ n s (f ∘ g) x rfl)⟩
  obtain ⟨B⟩ := closed_band a (J.j '' U) (J.open_image U op hu) (by
    rintro _ ⟨p,rfl⟩; exact ⟨f p,hf (mem_range_self _),rfl⟩)
  choose b hb eq using fun p => B.small (mem_range_self p)
  have eb : J.j ∘ b = B.b := funext eq
  have emb : IsEmbedding b := J.emb.of_comp_iff.mp (eb.symm ▸ B.emb)
  refine ⟨⟨b,emb,?_,?_,?_,?_,?_⟩⟩
  · intro z n s g x hx
    rw [J.smooth _ n s (b ∘ g) x rfl,← Function.comp_assoc,eb]
    exact B.smooth z n s g x hx
  · intro x
    exact J.emb.injective ((eq _).trans (B.base x))
  · intro p
    rw [← B.meets,← eq p]
    change _ ↔ _ ∈ range (J.j ∘ f)
    rw [range_comp,J.emb.injective.mem_set_image]
  · rintro _ ⟨z,rfl⟩; exact hb z
  · letI : T2Space N.X := N.smooth.topologicalManifold.hausdorff
    letI : T2Space J.L.X := J.L.smooth.topologicalManifold.hausdorff
    have cl := (isCompact_range ef.continuous).union (isCompact_range emb.continuous)
    rw [J.frontier _ cl.isClosed (hu.mono_left (union_subset hf (by
        rintro _ ⟨p,rfl⟩; exact hb p))) (cl.image J.emb.continuous).isClosed,
      image_union,← range_comp,← range_comp,eb]
    change J.j ⁻¹' _root_.frontier (range a.a ∪ range B.b) = _
    rw [B.edge,← eb]
    rw [← J.emb.injective.preimage_image (range fun x => b (x,1)),← range_comp]; rfl
end Extension

theorem enlarge_in {X : Type} [TopologicalSpace X] {A : Atlas X (d+1)} {S : Set X}
    (T : Trace A S k q m) (dim : k+q = d+1) (U : Fin m → Set T.N.X)
    (hu : ∀ i, IsOpen (U i) ∧ range (T.foot i) ⊆ U i)
    (apart : Pairwise fun i j => Disjoint (U i) (U j)) :
    ∃ E : T.Enlargement, ∀ i, E.footprint i ⊆ U i := by
  obtain ⟨J⟩ := extension T.N T.compact
  let V := fun i => U i ∩ (boundary T.N.smooth)ᶜ
  have sub (i) : range (T.foot i) ⊆ V i :=
    subset_inter (hu i).2 (fun _ hx => disjoint_left.mp (T.interiorFeet i) hx)
  have ex (i) : Nonempty (BandData T.N (T.foot i) (V i)) :=
    Extension.band dim _ (T.framed i).1 (T.framed i).2 (V i)
      ((hu i).1.inter (SmoothManifolds.isClosed_intrinsicBoundary _).isOpen_compl)
      (disjoint_left.mpr fun _ hx h => hx.2 h) (sub i) J
  let B := fun i => (ex i).some
  have all (i) : range (T.foot i) ∪ range (B i).b ⊆ U i :=
    (union_subset (sub i) (B i).small).trans inter_subset_left
  exact ⟨⟨fun i => (B i).b,fun i => (B i).emb,fun i => (B i).smooth,fun i => (B i).base,
    fun i => (B i).meets,fun i j h => (apart h).mono (all i) (all j),
    fun i => disjoint_left.mpr fun _ hx h => ((B i).small hx).2 h,fun i => (B i).edge⟩,all⟩

/-- Exterior enlargements on an arbitrary compact level, including a level
with vertical boundary. The user of the trace supplies only the dimension
identity. In particular a zero handle requires no choice of rim points. -/
theorem enlarge {X : Type} [TopologicalSpace X] {A : Atlas X (d+1)} {S : Set X}
    (T : Trace A S k q m) (dim : k+q = d+1) : Nonempty T.Enlargement := by
  letI : CompactSpace T.N.X := T.compact
  letI : T2Space T.N.X := T.N.smooth.topologicalManifold.hausdorff
  obtain ⟨U,hu,apart⟩ := neighborhoods (fun i => range (T.foot i))
    (fun i => (isCompact_range (T.framed i).1.continuous).isClosed) T.apart
  obtain ⟨E,_⟩ := enlarge_in T dim U hu apart
  exact ⟨E⟩

variable {d k q m : ℕ} {X : Type} [TopologicalSpace X] {A : Atlas X (d+1)} {S : Set X}
    {T : Trace A S k q m}

theorem foot_inside (E : T.Enlargement) (i) :
    range (T.foot i) ⊆ interior (E.footprint i) := by
  intro x hx
  by_contra h
  have f : x ∈ frontier (E.footprint i) := ⟨subset_closure (Or.inl hx),h⟩
  rw [Trace.Enlargement.footprint,E.frontier_eq] at f
  obtain ⟨p,rfl⟩ := f
  exact one_ne_zero ((E.meet i (p,1)).mp hx)

/-- Enlarge the unchanged product region by narrowing the individual bands. -/
theorem wider_exterior (E : T.Enlargement) (dim : k+q = d+1) :
    ∃ F : T.Enlargement, (∀ i, F.footprint i ⊆ interior (E.footprint i)) ∧
      E.outside ⊆ interior F.outside := by
  letI : T2Space T.N.X := T.N.smooth.topologicalManifold.hausdorff
  obtain ⟨F,all⟩ := enlarge_in T dim (fun i => interior (E.footprint i))
    (fun i => ⟨isOpen_interior,foot_inside E i⟩)
    (fun _ _ h => (E.apart h).mono interior_subset interior_subset)
  refine ⟨F,all,?_⟩
  have compact (i) : IsCompact (F.footprint i) :=
    (isCompact_range (T.framed i).1.continuous).union (isCompact_range (F.emb i).continuous)
  have op := (isClosed_iUnion_of_finite (fun i => (compact i).isClosed)).isOpen_compl
  exact (compl_subset_compl.mpr (iUnion_mono (fun i => show F.footprint i ⊆
    interior (E.footprint i) from all i))).trans
    (interior_maximal (compl_subset_compl.mpr (iUnion_mono fun _ => interior_subset)) op)

end IndexGeometry.TOP08.HandleBlockGeometry.Widen
noncomputable section
namespace IndexGeometry.TOP08.HandleBlockGeometry
open JointTopology HandleData Set Topology
open scoped unitInterval
open Classical
variable {X : Type} [TopologicalSpace X] {d k q m : ℕ}
namespace ProductRegion
variable (R : ProductRegion X)

def up : ↥R.base ≃ₜ ↥R.top := R.upValue

def reverse : ProductRegion X := R.reverseValue

theorem reverse_at (x : ↥R.base) (t) :
    R.reverse.map (R.up x,t) = R.map (x,unitInterval.symm t) := by
  change R.map (R.up.symm (R.up x),_) = _
  rw [R.up.symm_apply_apply]

theorem reverse_range : range R.reverse.map = range R.map := by
  ext x
  constructor
  · rintro ⟨z,rfl⟩; exact ⟨(R.up.symm z.1,unitInterval.symm z.2),rfl⟩
  · rintro ⟨⟨y,t⟩,rfl⟩
    exact ⟨(R.up y,unitInterval.symm t),by rw [reverse_at,unitInterval.symm_symm]⟩

theorem reverse_top : R.reverse.top = R.base := by
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    change R.map (R.up.symm z,unitInterval.symm 1) ∈ R.base
    rw [unitInterval.symm_one,R.zero]
    exact (R.up.symm z).property
  · intro hx
    exact ⟨R.up ⟨x,hx⟩,by dsimp only; rw [reverse_at,unitInterval.symm_one,R.zero]⟩

theorem reverse_side {S : Set X} (h : ∀ z, R.map z ∈ S ↔ z.1.val ∈ S)
    (z : ↥R.reverse.base × I) : R.reverse.map z ∈ S ↔ z.1.val ∈ S := by
  have e := congrArg Subtype.val (R.up.apply_symm_apply z.1)
  change R.map (R.up.symm z.1,1) = z.1.val at e
  exact (h _).trans ((h (R.up.symm z.1,1)).symm.trans (by rw [e]))

theorem symm_plot {n} {s : Set (SmoothManifolds.ModelData.Euclidean n)}
    {f : s → I} {x : s} (h : ambient Subtype.val s f x) :
    ambient Subtype.val s (unitInterval.symm ∘ f) x := by
  obtain ⟨U,ho,hx,g,hg,he⟩ := h
  exact ⟨U,ho,hx,fun x => 1-g x,contDiffOn_const.sub hg,
    he.mono fun _ h => congrArg (fun y : ℝ => 1-y) h⟩

theorem reverse_regular {A : Atlas X d} (h : R.regular A) : R.reverse.regular A := by
  intro z n s f x _
  let g : s → ↥R.base := fun t => R.up.symm (f t).1
  let u := Prod.snd ∘ f
  have e : (R.map ∘ fun t => (g t,(1:I))) = Subtype.val ∘ Prod.fst ∘ f :=
    funext fun t => congrArg Subtype.val (R.up.apply_symm_apply (f t).1)
  have ht : restricted A R.reverse.base s (Prod.fst ∘ f) x ↔ restricted A R.base s g x := by
    have eq := h _ n s (fun t => (g t,1)) x rfl
    rw [e] at eq
    have c : ambient Subtype.val s (fun _ => (1:I)) x :=
      ⟨univ,isOpen_univ,mem_univ _,fun _ => 1,contDiffOn_const,Filter.EventuallyEq.rfl⟩
    exact eq.symm.trans (and_iff_left c)
  have hu : ambient Subtype.val s u x ↔ ambient Subtype.val s (unitInterval.symm ∘ u) x :=
    ⟨symm_plot,fun v => by simpa [Function.comp_def] using symm_plot v⟩
  exact (and_congr ht hu).trans (h _ n s (fun t => (g t,unitInterval.symm (u t))) x rfl)

theorem top_compact (h : IsCompact R.base) : IsCompact R.top := by
  letI := isCompact_iff_compactSpace.mp h
  exact isCompact_range (R.emb.continuous.comp (continuous_id.prodMk continuous_const))

theorem top_subset : R.top ⊆ range R.map := fun _ ⟨x,hx⟩ => ⟨(x,1),hx⟩

theorem top_disjoint : Disjoint R.base R.top := by
  apply disjoint_left.mpr
  rintro x hx ⟨y,hy⟩
  exact one_ne_zero (Prod.mk.inj (R.emb.injective (hy.trans (R.zero ⟨x,hx⟩).symm))).2

end ProductRegion
end IndexGeometry.TOP08.HandleBlockGeometry
noncomputable section
namespace IndexGeometry.TOP08.HandleBlockGeometry
open JointTopology HandleData Set Topology Structures HandleOrder
open scoped unitInterval
open Classical
variable {d : ℕ}

theorem body_tests (W : Body.{0} d) : @tests W.X _ d (patches W.smooth.smoothStructure.val) =
    @charts d _ _ _ W.smooth := by
  funext n s f x
  apply propext
  unfold tests charts patches
  simp only [forall_mem_image]

namespace Ends
variable {M : Closed.{0} d} {W : Body.{0} (d+1)} {i : M.X → W.X}
    (J : Collar M.smooth W i) {r : ℝ} (hr : r ∈ Ioo 0 J.width)

theorem time_smooth (t) : matchesAt (ambient Subtype.val) (ambient Subtype.val) (time J hr) t := by
  intro n s f x _
  constructor
  · rintro ⟨U,ho,hx,g,hg,e⟩
    exact ⟨U,ho,hx,fun z => r*g z,contDiffOn_const.mul hg,
      e.mono fun _ h => congrArg (fun a => r*a) h⟩
  · rintro ⟨U,ho,hx,g,hg,e⟩
    refine ⟨U,ho,hx,fun z => g z/r,hg.div_const _,e.mono fun y h => ?_⟩
    change g y.val = r*(f y).val at h
    change g y.val/r = (f y).val
    rw [h,mul_div_cancel_left₀ _ hr.1.ne']

def slab (hr : r ∈ Ioo 0 J.width) : ProductRegion W.X := slabValue J hr

theorem regular : (slab J hr).regular (patches W.smooth.smoothStructure.val) := by
  intro z n s f x _
  let g : s → M.X := fun t => (coord J).symm (f t).1
  let u := Prod.snd ∘ f
  let t : Ico (0:ℝ) J.width := ⟨0,le_rfl,J.pos⟩
  have e : (J.j ∘ fun y => (g y,t)) = Subtype.val ∘ Prod.fst ∘ f :=
    funext fun y => (J.base (g y)).trans (congrArg Subtype.val ((coord J).apply_symm_apply (f y).1))
  have hg : restricted (patches W.smooth.smoothStructure.val) (slab J hr).base s
      (Prod.fst ∘ f) x ↔ charts M.smooth s g x := by
    have eq := J.product.2 _ n s (fun y => (g y,t)) x rfl
    rw [e] at eq
    have c : ambient Subtype.val s (fun _ => t) x :=
      ⟨univ,isOpen_univ,mem_univ _,fun _ => 0,contDiffOn_const,Filter.EventuallyEq.rfl⟩
    unfold restricted
    rw [body_tests]
    exact eq.symm.trans (and_iff_left c)
  rw [body_tests]
  exact (and_congr hg (time_smooth J hr _ n s u x rfl)).trans
    (J.product.2 _ n s (fun y => (g y,time J hr (u y))) x rfl)

theorem slab_at (x : M.X) (t : I) :
    (slab J hr).map (coord J x,t) = J.j (x,time J hr t) := by
  change J.j ((coord J).symm (coord J x),_) = _
  rw [Homeomorph.symm_apply_apply]

theorem slab_top : (slab J hr).top = range (fun x => J.j (x,⟨r,hr.1.le,hr.2⟩)) := by
  have e : time J hr 1 = ⟨r,hr.1.le,hr.2⟩ := Subtype.ext (mul_one _)
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨(coord J).symm y,by change J.j _ = J.j (_,time J hr 1); rw [e]⟩
  · rintro ⟨y,rfl⟩
    exact ⟨coord J y,by dsimp only; rw [slab_at,e]⟩

theorem slab_range : range (slab J hr).map = strip J r ∪ (slab J hr).top := by
  rw [slab_top]
  ext x
  constructor
  · rintro ⟨⟨y,t⟩,rfl⟩
    have le : (time J hr t).val ≤ r := mul_le_of_le_one_right hr.1.le t.property.2
    rcases le.eq_or_lt with e|lt
    · exact Or.inr ⟨(coord J).symm y,congrArg (fun u => J.j ((coord J).symm y,u))
        (Subtype.ext e.symm)⟩
    · exact Or.inl ⟨((coord J).symm y,time J hr t),lt,rfl⟩
  · rintro (⟨⟨y,t⟩,h,rfl⟩|⟨y,rfl⟩)
    · let u : I := ⟨t.val/r,div_nonneg t.property.1 hr.1.le,(div_le_one hr.1).mpr
        (show t.val < r from h).le⟩
      refine ⟨(coord J y,u),?_⟩
      rw [slab_at,show time J hr u = t from Subtype.ext (mul_div_cancel₀ _ hr.1.ne')]
    · exact ⟨(coord J y,1),by rw [slab_at,show time J hr 1 = ⟨r,hr.1.le,hr.2⟩ from
        Subtype.ext (mul_one _)]⟩
end Ends

namespace Borders
open Ends
variable {M N : Closed.{0} d} {C : Cobordism M N} {J : Collared C} {xs}
  (p : Relative J xs)

def start := slab J.left p.ha
def finish := (slab J.right p.hb).reverse

theorem start_base : (start p).base = range C.incoming.map := rfl

theorem start_regular : (start p).regular (patches C.W.smooth.smoothStructure.val) :=
  Ends.regular J.left p.ha

theorem finish_regular : (finish p).regular (patches C.W.smooth.smoothStructure.val) :=
  ProductRegion.reverse_regular _ (Ends.regular J.right p.hb)

theorem start_top : (start p).top = range (p.embed ∘ p.middle.incoming.map) := by
  unfold start
  rw [slab_top,show p.embed ∘ p.middle.incoming.map = _ from funext p.left]

theorem finish_base : (finish p).base = range (p.embed ∘ p.middle.outgoing.map) := by
  change (slab J.right p.hb).top = _
  rw [slab_top,show p.embed ∘ p.middle.outgoing.map = _ from funext p.right]

theorem finish_top : (finish p).top = range C.outgoing.map :=
  ProductRegion.reverse_top _

theorem start_range : range (start p).map = strip J.left p.a ∪ (start p).top :=
  slab_range J.left p.ha

theorem finish_range : range (finish p).map = strip J.right p.b ∪ (finish p).base :=
  (ProductRegion.reverse_range _).trans (slab_range J.right p.hb)

theorem meet_start : range (start p).map ∩ range p.embed = (start p).top := by
  have h : (start p).top ⊆ range p.embed := by rw [start_top]; exact range_comp_subset_range _ _
  rw [p.image] at h
  rw [start_range,p.image]
  grind

theorem meet_finish : (range (start p).map ∪ range p.embed) ∩ range (finish p).map =
    (finish p).base := by
  have h : (finish p).base ⊆ range p.embed := by rw [finish_base]; exact range_comp_subset_range _ _
  have g : (start p).top ⊆ range p.embed := by rw [start_top]; exact range_comp_subset_range _ _
  have a := Set.disjoint_left.mp p.apart
  rw [p.image] at h g
  rw [start_range,finish_range,p.image]
  grind

theorem finish_cut : range p.embed ∩ range (finish p).map = (finish p).base := by
  apply Subset.antisymm
  · exact (inter_subset_inter subset_union_right (Subset.refl _)).trans (meet_finish p).subset
  · apply subset_inter
    · rw [finish_base]
      exact range_comp_subset_range _ _
    · intro x hx
      exact ⟨(⟨x,hx⟩,0),(finish p).zero _⟩

theorem cover : range (start p).map ∪ range p.embed ∪ range (finish p).map = univ := by
  rw [start_range,finish_range,p.image]
  grind
end Borders
end IndexGeometry.TOP08.HandleBlockGeometry

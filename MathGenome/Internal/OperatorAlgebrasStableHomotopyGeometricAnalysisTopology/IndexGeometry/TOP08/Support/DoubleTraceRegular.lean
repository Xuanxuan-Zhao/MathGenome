import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.AtlasComparison
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.DoubleTraceRegular
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Intersections
import Mathlib.Analysis.Calculus.DerivativeTest

noncomputable section
namespace IndexGeometry.TOP08.DoubleTraceRegular
open GEO12 IndexGeometry.TOP08.Geometry IntersectionSpec DoubleTraceSpec DoubleTraceRegularSpec Set Filter
open scoped Manifold ContDiff Topology Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

section Calculus
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

omit [FiniteDimensional ℝ W] in
private theorem inverseSmooth {G : V → W} {x : V} {L : V ≃L[ℝ] W}
    (hg : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ G z) (hd : HasFDerivAt G (L : V →L[ℝ] W) x) :
    ∃ J : W → V, J (G x) = x ∧ (∀ᶠ z in 𝓝 x, J (G z) = z) ∧
      ∀ᶠ y in 𝓝 (G x), ContDiffAt ℝ ∞ J y ∧ G (J y) = y := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have h := hg.self_of_nhds
  let e := h.toOpenPartialHomeomorph G hd hn
  have he : x ∈ e.source := h.mem_toOpenPartialHomeomorph_source hd hn
  have ht : G x ∈ e.target := e.map_source he
  have hj : Tendsto e.symm (𝓝 (G x)) (𝓝 x) := by
    simpa only [show e.symm (G x) = x from e.left_inv he] using (e.symm.continuousAt ht).tendsto
  have hc := (h.continuousAt_fderiv hn).tendsto
  rw [hd.fderiv] at hc
  refine ⟨e.symm,e.left_inv he,?_,?_⟩
  · filter_upwards [e.open_source.mem_nhds he] with z hz using e.left_inv hz
  filter_upwards [hj.eventually hg,hj (hc L.nhds),e.open_target.mem_nhds ht] with y hy hi ht'
  obtain ⟨A,hA⟩ := hi
  refine ⟨e.contDiffAt_symm (f₀' := A) ht' ?_ hy,e.right_inv ht'⟩
  rw [hA]
  exact (hy.differentiableAt (by simp)).hasFDerivAt

private theorem curve {F : V → W} {x : V} {A : V →L[ℝ] W} (l : V →L[ℝ] ℝ)
    (hf : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ F z) (hz : F x = 0)
    (hd : HasFDerivAt F A x) (hb : Function.Bijective (A.prod l)) :
    ∃ γ : ℝ → V, γ 0 = x ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ γ t ∧ deriv γ t ≠ 0 ∧
        F (γ t) = 0 ∧ l (γ t) - l x = t) ∧
      (∀ᶠ z in 𝓝 x, F z = 0 → γ (l z - l x) = z) ∧
      A (deriv γ 0) = 0 ∧ l (deriv γ 0) = 1 := by
  let G := fun z => (F z,l z - l x)
  let L := ContinuousLinearEquiv.ofBijective (A.prod l)
    (LinearMap.ker_eq_bot.mpr hb.1) (LinearMap.range_eq_top.mpr hb.2)
  have hG : HasFDerivAt G (L : V →L[ℝ] W × ℝ) x :=
    hd.prodMk (l.hasFDerivAt.sub_const _)
  obtain ⟨J,hj,hl,hr⟩ := inverseSmooth (G := G) (hg := hf.mono fun _ h =>
    h.prodMk (l.contDiff.contDiffAt.sub contDiffAt_const)) hG
  have h0 : G x = (0,0) := Prod.ext hz (sub_self _)
  rw [h0] at hj hr
  let γ := fun t : ℝ => J (0,t)
  have ht : Tendsto (fun t : ℝ => ((0 : W),t)) (𝓝 0) (𝓝 (0,0)) :=
    (continuous_const.prodMk continuous_id).continuousAt
  have good : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ γ t ∧ G (γ t) = (0,t) := by
    filter_upwards [ht.eventually hr] with t h
    exact ⟨h.1.comp t (contDiffAt_const.prodMk contDiffAt_id),h.2⟩
  have dl : ∀ᶠ t in 𝓝 (0 : ℝ), l (deriv γ t) = 1 := by
    filter_upwards [good,good.eventually_nhds] with t h he
    have a := (h.1.differentiableAt (by simp)).hasDerivAt
    have b : HasDerivAt (fun s => l (γ s) - l x) (l (deriv γ t)) t :=
      (l.hasFDerivAt.comp_hasDerivAt t a).sub_const _
    exact (b.congr_of_eventuallyEq (f₁ := id)
      (he.mono fun _ k => (congrArg Prod.snd k.2).symm)).unique (hasDerivAt_id _)
  refine ⟨γ,hj,?_,?_,?_,dl.self_of_nhds⟩
  · filter_upwards [good,dl] with t h he
    exact ⟨h.1,fun eq => by simp [eq] at he,congrArg Prod.fst h.2,congrArg Prod.snd h.2⟩
  · filter_upwards [hl] with z he h
    change J (F z,_) = _ at he
    rwa [h] at he
  · have h' : HasFDerivAt F A (γ 0) := by rw [show γ 0 = x from hj]; exact hd
    have a := h'.comp_hasDerivAt 0 (good.self_of_nhds.1.differentiableAt (by simp)).hasDerivAt
    exact (a.congr_of_eventuallyEq (f₁ := fun _ => 0)
      (good.mono fun _ h => (congrArg Prod.fst h.2).symm)).unique (hasDerivAt_const _ _)
end Calculus

private theorem same {X : Type} {p q : X × X} :
    pair p = pair q ↔ p = q ∨ p = q.swap := by
  change Quotient.mk (unordered X) p = Quotient.mk _ q ↔ _
  rw [Quotient.eq]
  change ({p.1,p.2} : Set X) = {q.1,q.2} ↔ _
  rw [Set.pair_eq_pair_iff,Prod.ext_iff,Prod.ext_iff (x := p) (y := q.swap)]
  rfl

private theorem quotientOpen {X : Type} [TopologicalSpace X] :
    IsOpenQuotientMap (@pair X) := by
  refine ⟨Quotient.mk_surjective,continuous_quotient_mk',?_⟩
  intro s hs
  apply isOpen_coinduced.mpr
  change IsOpen (pair ⁻¹' (pair '' s))
  have eq : pair ⁻¹' (pair '' s) = s ∪ Prod.swap ⁻¹' s := by
    ext p
    simp only [mem_preimage,mem_image,same,mem_union]
    grind
  rw [eq]
  exact hs.union (hs.preimage continuous_swap)

variable (d : Data)

theorem ofOrdered {p : d.X × d.X} (hp : p ∈ doubles d) (h : Ordered d p) :
    Chart d (pair p) := by
  let : T2Space (Pair d.X) := by
    apply (t2Space_iff_of_isOpenQuotientMap quotientOpen).mpr
    simp only [same, ofPred_or]
    exact (isClosed_eq continuous_fst continuous_snd).union
      (isClosed_eq continuous_fst (continuous_swap.comp continuous_snd))
  obtain ⟨a,γ,r,h0,hc,_,ha,he⟩ := h
  obtain ⟨A,B,ho,hb,hx,hy,hd⟩ := t2_separation hp.1
  have hz : (0 : ℝ) ∈ domain d p := by unfold domain; split <;> simp
  have cl : IsClosed (domain d p) := by unfold domain; split <;> simp [isClosed_Ici]
  have ca := (ha.self_of_nhdsWithin hz).1
  have mem := ca.preimage_mem_nhdsWithin ((ho.prod hb).mem_nhds
    (show a 0 ∈ A ×ˢ B by rw [h0]; exact ⟨hx,hy⟩))
  obtain ⟨V,hV,op,hv⟩ := mem_nhdsWithin.mp (inter_mem ha mem)
  obtain ⟨K,hK,hk,sub⟩ := exists_compact_subset hV op
  let U := K ∩ domain d p
  have hu : U ∈ 𝓝[domain d p] (0 : ℝ) :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hk)) self_mem_nhdsWithin
  have H (t) (ht : t ∈ U) := hv (show t ∈ V ∩ domain d p from ⟨sub ht.1,ht.2⟩)
  have co : ContinuousOn a U := fun t ht => (H t ht).1.1.mono inter_subset_right
  let : CompactSpace U := isCompact_iff_compactSpace.mp (hK.inter_right cl)
  have cp := (show Continuous (@pair d.X) from continuous_quotient_mk').comp_continuousOn co
  refine ⟨a,by rw [h0],U,hu,co,(cp.domRestrict.isClosedEmbedding ?_).isEmbedding,?_,?_,
    fun t ht _ => (H t ht).1.2.2.1,fun e => (hp.1 (by rwa [h0] at e)).elim⟩
  · intro t u eq
    rcases same.mp eq with h|h
    · exact Subtype.ext ((H t t.property).1.2.2.2.symm.trans
        ((congrArg r h).trans (H u u.property).1.2.2.2))
    · exact (Set.disjoint_left.mp hd (H t t.property).2.1
        (show (a t).1 ∈ B by rw [h]; exact (H u u.property).2.2)).elim
  · have hr : r p = 0 := by rw [← h0]; exact (ha.self_of_nhdsWithin hz).2.2.2
    have hn : ∀ᶠ q in 𝓝 p, q ∈ doubles d → pair q ∈ (pair ∘ a) '' U := by
      filter_upwards [he,hc.preimage_mem_nhds (show K ∈ 𝓝 (r p) by
        rw [hr]; exact mem_interior_iff_mem_nhds.mp hk)] with q hq hq' hm
      exact ⟨r q,⟨hq',(hq hm).1⟩,congrArg pair (hq hm).2⟩
    obtain ⟨W,hw,ow,pw⟩ := mem_nhds_iff.mp hn
    have o := quotientOpen.isOpenMap W ow
    refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨_,o.mem_nhds (mem_image_of_mem _ pw),o.inter_closure.trans
        (closure_minimal ?_ ((hK.inter_right cl).image_of_continuousOn cp).isClosed)⟩
    rintro _ ⟨⟨q,hq,rfl⟩,⟨s,hs,eq⟩⟩
    apply hw hq
    rcases same.mp eq with rfl|rfl
    · exact hs
    · exact ⟨hs.1.symm,hs.2.symm⟩
  · rintro _ ⟨t,ht,rfl⟩
    exact subset_closure ⟨_,(H t ht).1.2.2.1,rfl⟩

abbrev V := E d.X.dim × E d.X.dim
abbrev R : Set (V d) := range d.X.model ×ˢ range d.X.model
abbrev A (p : d.X × d.X) : V d →L[ℝ] E d.M.dim :=
  (D d p.1).comp (ContinuousLinearMap.fst ℝ _ _) -
  (D d p.2).comp (ContinuousLinearMap.snd ℝ _ _)
abbrev back (p : d.X × d.X) (z : V d) : d.X × d.X :=
  ((extChartAt d.X.model p.1).symm z.1,(extChartAt d.X.model p.2).symm z.2)

private theorem transfer {p : d.X × d.X}
    (F : V d → E d.M.dim) (l : V d →L[ℝ] ℝ) (γ : ℝ → V d)
    (h0 : γ 0 = coords d p p)
    (hγ : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ γ t ∧ deriv γ t ≠ 0 ∧
      F (γ t) = 0 ∧ l (γ t) - l (coords d p p) = t)
    (hi : ∀ᶠ z in 𝓝 (coords d p p), F z = 0 → γ (l z - l (coords d p p)) = z)
    (hd : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ R d ↔ t ∈ domain d p)
    (hf : ∀ᶠ q in 𝓝 p, F (coords d p q) = 0 ↔ q ∈ doubles d) : Ordered d p := by
  let c := coords d p
  let a := back d p ∘ γ
  let r := fun q => l (c q) - l (c p)
  have cc : ContinuousAt c p :=
    ((continuousAt_extChartAt _).comp (f := Prod.fst) continuousAt_fst).prodMk
      ((continuousAt_extChartAt _).comp (f := Prod.snd) continuousAt_snd)
  have cr : ContinuousAt r p := (l.continuous.continuousAt.comp cc).sub continuousAt_const
  have inv : ∀ᶠ q in 𝓝 p, back d p (c q) = q := by
    filter_upwards [continuousAt_fst.preimage_mem_nhds
      (extChartAt_source_mem_nhds (I := d.X.model) p.1),continuousAt_snd.preimage_mem_nhds
      (extChartAt_source_mem_nhds (I := d.X.model) p.2)] with q h k
    exact Prod.ext ((extChartAt d.X.model p.1).left_inv h) ((extChartAt d.X.model p.2).left_inv k)
  have a0 : a 0 = p := by unfold a; rw [Function.comp_apply,h0]; exact inv.self_of_nhds
  have cg : Tendsto γ (𝓝 0) (𝓝 (c p)) := by rw [show c p = γ 0 from h0.symm]; exact hγ.self_of_nhds.1.continuousAt.tendsto
  have ca : ContinuousAt a 0 := by
    have h : ContinuousAt (back d p) (c p) :=
      ((continuousAt_extChartAt_symm _).comp (f := Prod.fst) continuousAt_fst).prodMk
        ((continuousAt_extChartAt_symm _).comp (f := Prod.snd) continuousAt_snd)
    exact (show ContinuousAt (back d p) (γ 0) by rw [h0]; exact h).comp
      hγ.self_of_nhds.1.continuousAt
  refine ⟨a,γ,r,a0,cr,hγ.mono fun _ h => ⟨h.1,h.2.1⟩,?_,?_⟩
  · have tr : Tendsto γ (𝓝[domain d p] 0) (𝓝[R d] (c p)) :=
      tendsto_nhdsWithin_iff.mpr ⟨cg.mono_left nhdsWithin_le_nhds,by
        filter_upwards [hd.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t h ht
        exact h.mpr ht⟩
    have ta : Tendsto a (𝓝 0) (𝓝 p) := by rw [← a0]; exact ca
    rw [show c p = (extChartAt d.X.model p.1 p.1,extChartAt d.X.model p.2 p.2) from rfl,
      show R d = range d.X.model ×ˢ range d.X.model from rfl,nhdsWithin_prod_eq] at tr
    filter_upwards [tr (prod_mem_prod (extChartAt_target_mem_nhdsWithin p.1)
      (extChartAt_target_mem_nhdsWithin p.2)),hγ.filter_mono nhdsWithin_le_nhds,
      (ta.eventually hf).filter_mono nhdsWithin_le_nhds] with t ht h he
    have e : c (a t) = γ t := Prod.ext ((extChartAt d.X.model p.1).right_inv ht.1)
      ((extChartAt d.X.model p.2).right_inv ht.2)
    have cb : ContinuousAt (back d p) (γ t) :=
      ((continuousAt_extChartAt_symm'' ht.1).comp (f := Prod.fst) continuousAt_fst).prodMk
        ((continuousAt_extChartAt_symm'' ht.2).comp (f := Prod.snd) continuousAt_snd)
    refine ⟨(cb.comp h.1.continuousAt).continuousWithinAt,e,he.mp ?_,?_⟩
    · change F (c _) = _; rw [e]; exact h.2.2.1
    · unfold r; rw [e]; exact h.2.2.2
  · have hr : Tendsto r (𝓝 p) (𝓝 0) := by simpa [r] using cr.tendsto
    filter_upwards [hf,cc.eventually hi,hr.eventually hd,inv] with q h k m i hq
    have eq : γ (r q) = c q := k (h.mpr hq)
    refine ⟨m.mp ?_,by unfold a; rw [Function.comp_apply,eq,i]⟩
    rw [eq]
    exact ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩

open GEO12.Support.AtlasComparison

private theorem extend {X M : Space} {f : X → M} (h : GEO12.Smooth X M f) (x : X) :
    ∃ H : E X.dim → E M.dim,
      (∀ᶠ z in 𝓝 (extChartAt X.model x x), ContDiffAt ℝ ∞ H z) ∧
      HasFDerivAt H (mfderiv X.model M.model f x) (extChartAt X.model x x) ∧
      ∀ᶠ y in 𝓝 x, H (extChartAt X.model x y) = extChartAt M.model (f x) (f y) := by
  obtain ⟨hc,hd⟩ := contMDiff_iff.mp h
  have hn := hc.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (I := M.model) (f x))
  rw [← map_extChartAt_symm_nhdsWithin_range (I := X.model) x] at hn
  obtain ⟨U,ho,hx,H,hH,he⟩ := allCharts Seeley.halfSpaceExtension X x _ _ _
    (inter_mem (extChartAt_target_mem_nhdsWithin (I := X.model) x) hn) (hd x (f x))
  have der := ((hH.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have eq := (der.hasFDerivWithinAt.congr_of_eventuallyEq he.symm
    (he.symm.self_of_nhdsWithin (mem_range_self _))).fderivWithin X.model.uniqueDiffWithinAt_image
  refine ⟨H,?_,?_,?_⟩
  · filter_upwards [ho.mem_nhds hx] with z hz using hH.contDiffAt (ho.mem_nhds hz)
  · have ee : (mfderiv X.model M.model f x : E X.dim →L[ℝ] E M.dim) = fderiv ℝ H (extChartAt X.model x x) :=
      ((h x).mdifferentiableAt (by simp)).mfderiv_abuse.trans eq
    rw [ee]
    exact der
  · rw [← map_extChartAt_nhds] at he
    filter_upwards [eventually_map.mp he, extChartAt_source_mem_nhds (I := X.model) x] with y hy hs
    change H (extChartAt X.model x y) =
      extChartAt M.model (f x) (f ((extChartAt X.model x).symm (extChartAt X.model x y))) at hy
    rwa [(extChartAt X.model x).left_inv hs] at hy

private theorem equation {p : d.X × d.X} (hp : p ∈ doubles d) :
    ∃ F : V d → E d.M.dim,
      (∀ᶠ z in 𝓝 (coords d p p), ContDiffAt ℝ ∞ F z) ∧ F (coords d p p) = 0 ∧
      HasFDerivAt F (A d p) (coords d p p) ∧
      ∀ᶠ q in 𝓝 p, F (coords d p q) = 0 ↔ q ∈ doubles d := by
  obtain ⟨H,hH,dH,eH⟩ := extend d.smooth p.1
  obtain ⟨K,hK,dK,eK⟩ := extend d.smooth p.2
  rw [← hp.2] at eK
  let F := fun z : V d => H z.1 - K z.2
  have he : ∀ᶠ q in 𝓝 p, F (coords d p q) = 0 ↔ q ∈ doubles d := by
    have c := d.smooth.continuous
    have m := extChartAt_source_mem_nhds (I := d.M.model) (d.f p.1)
    have n : (extChartAt d.M.model (d.f p.1)).source ∈ 𝓝 (d.f p.2) := hp.2 ▸ m
    filter_upwards [continuousAt_fst.eventually eH,continuousAt_snd.eventually eK,
      (c.comp continuous_fst).continuousAt.preimage_mem_nhds m,
      (c.comp continuous_snd).continuousAt.preimage_mem_nhds n,
      (isClosed_eq continuous_fst continuous_snd).isOpen_compl.mem_nhds hp.1] with q h k a b ne
    change H _ - K _ = 0 ↔ q.1 ≠ q.2 ∧ _
    rw [sub_eq_zero,h,k]
    exact ⟨fun e => ⟨ne,(extChartAt d.M.model (d.f p.1)).injOn a b e⟩,
      fun e => congrArg _ e.2⟩
  refine ⟨F,?_,he.self_of_nhds.mpr hp,
    (dH.comp (coords d p p) hasFDerivAt_fst).sub (dK.comp (coords d p p) hasFDerivAt_snd),he⟩
  filter_upwards [continuousAt_fst.eventually hH,continuousAt_snd.eventually hK] with z h k
  exact (h.comp z contDiffAt_fst).sub (k.comp z contDiffAt_snd)

private theorem half {X : Space} {x : X} (hx : x ∈ X.model.boundary X) :
    ∃ i : Fin X.dim, i.val + 1 = X.dim ∧ ∀ z : E X.dim, z ∈ range X.model ↔ 0 ≤ z i := by
  have h : range X.model ≠ univ := by
    intro e
    change extChartAt X.model x x ∈ frontier (range X.model) at hx
    simp [e] at hx
  rw [modelRange] at h ⊢
  generalize X.dim = n at h ⊢
  generalize X.kind = k at h ⊢
  cases k <;> cases n
  all_goals first | exact (h rfl).elim | exact ⟨Fin.last _,rfl,fun _ => Iff.rfl⟩

private theorem depthZero {X : Space} {x : X} (hx : x ∈ X.model.boundary X)
    {i : Fin X.dim} (hi : ∀ z : E X.dim, z ∈ range X.model ↔ 0 ≤ z i) :
    extChartAt X.model x x i = 0 := by
  refine le_antisymm (le_of_not_gt fun h => ?_) ((hi _).mp (mem_range_self _))
  apply (X.model.isBoundaryPoint_iff_not_isInteriorPoint x).mp hx
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [(continuous_apply i).continuousAt.eventually (lt_mem_nhds h)] with z hz
  exact (hi z).mpr (le_of_lt hz)

abbrev J (x : d.P) : E d.P.dim →L[ℝ] E d.X.dim :=
  mfderiv d.P.model d.X.model d.j.incl x

private theorem marked (x : d.P) : d.j.incl x ∈ d.X.model.boundary d.X := by
  rw [← d.full]; exact mem_range_self _

private theorem tangent (x : d.P) {i : Fin d.X.dim}
    (hi : ∀ z : E d.X.dim, z ∈ range d.X.model ↔ 0 ≤ z i) :
    ∀ v : E d.X.dim, v i = 0 → ∃ w, J d x w = v := by
  let L : E d.X.dim →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hx : d.P.model.IsInteriorPoint x := by
    apply (d.P.model.isInteriorPoint_iff_not_isBoundaryPoint x).mpr
    change x ∉ d.P.model.boundary d.P
    simp [d.j.noBoundary]
  obtain ⟨H,_,dh,he⟩ := extend d.j.embedding.1.1 x
  let c := extChartAt d.P.model x x
  have hm : IsLocalMin (L ∘ H) c := by
    have h0 : L (H c) = 0 := by
      rw [show H c = _ from he.self_of_nhds]
      exact depthZero (marked d x) hi
    unfold IsLocalMin
    rw [← nhdsWithin_eq_nhds.mpr (range_mem_nhds_isInteriorPoint hx),← map_extChartAt_nhds]
    apply eventually_map.mpr
    filter_upwards [he] with y hy
    change L (H c) ≤ L (H _)
    rw [h0,hy]
    exact (hi _).mp (mem_range_self _)
  have zero : L.comp (J d x) = 0 := (L.hasFDerivAt.comp c dh).fderiv.symm.trans hm.fderiv_eq_zero
  have sub : LinearMap.range (J d x).toLinearMap ≤ LinearMap.ker L.toLinearMap := by
    rintro _ ⟨v,rfl⟩
    exact DFunLike.congr_fun zero v
  have ne : L.toLinearMap ≠ 0 := by
    intro e
    exact one_ne_zero (show (1 : ℝ) = 0 from DFunLike.congr_fun e (fun _ => 1))
  have eq := Submodule.eq_of_le_of_finrank_eq sub (by
    rw [LinearMap.finrank_range_of_inj (show Function.Injective (J d x).toLinearMap from
      d.j.embedding.1.2 x)]
    have a := Module.Dual.finrank_ker_add_one_of_ne_zero ne
    simp only [E,Module.finrank_pi, Fintype.card_fin] at a ⊢
    have := d.j.dim
    omega)
  intro v hv
  exact (show v ∈ LinearMap.range (J d x).toLinearMap by rw [eq]; exact hv)

private theorem normal (x : d.P) {i : Fin d.X.dim} (hi : i.val + 1 = d.X.dim)
    {j : Fin d.M.dim} (hj : j.val + 1 = d.M.dim) (v : E d.X.dim) :
    (v i = 0 ↔ D d (d.j.incl x) v j = 0) ∧
    (0 < v i ↔ 0 < D d (d.j.incl x) v j) := by
  let T := D d (d.j.incl x)
  have neg (w : E d.X.dim) (hw : w i < 0) : T w j < 0 := by
    obtain ⟨_,k,hk,e⟩ := d.neat _ w ⟨marked d x,i,hi,hw⟩
    rwa [show j = k from Fin.ext (by omega)]
  have pos (w : E d.X.dim) (hw : 0 < w i) : 0 < T w j := by
    have h := neg (-w) (by simpa using hw)
    simpa using h
  have zero (h : v i = 0) : T v j = 0 := by
    by_contra ne
    let w : E d.X.dim := fun _ => -1
    have e := neg (w - (T w j / T v j) • v) (by simp [w,h])
    simp only [map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
      div_mul_cancel₀ _ ne,sub_self,lt_self_iff_false] at e
  rcases lt_trichotomy (v i) 0 with h|h|h
  · have := neg v h
    change (_ ↔ T v j = 0) ∧ (_ ↔ 0 < T v j)
    constructor <;> constructor <;> intro <;> linarith
  · simp [h,show D d (d.j.incl x) v j = 0 from zero h]
  · have := pos v h
    change (_ ↔ T v j = 0) ∧ (_ ↔ 0 < T v j)
    constructor <;> constructor <;> intro <;> linarith

abbrev Lmark (x : d.B) : E d.B.dim →L[ℝ] E d.M.dim :=
  mfderiv d.B.model d.M.model d.l.incl x

private theorem edgeD (x : d.P) (w : E d.P.dim) :
    D d (d.j.incl x) (J d x w) = Lmark d (d.g x) (DG d x w) := by
  have eq : d.f ∘ d.j.incl = d.l.incl ∘ d.g := funext d.edge
  have a := mfderiv_comp_apply x ((d.smooth _).mdifferentiableAt (by simp))
    ((d.j.embedding.1.1 x).mdifferentiableAt (by simp)) w
  have b := mfderiv_comp_apply x ((d.l.embedding.1.1 _).mdifferentiableAt (by simp))
    ((d.immersion.1 x).mdifferentiableAt (by simp)) w
  exact a.symm.trans ((congrArg (fun f : d.P → d.M =>
    (mfderiv d.P.model d.M.model f x : E d.P.dim →L[ℝ] E d.M.dim) w) eq).trans b)

private theorem dimensions :
    Module.finrank ℝ (V d) = Module.finrank ℝ (E d.M.dim × ℝ) := by
  simp only [V,E,Module.finrank_prod,Module.finrank_pi,Fintype.card_fin,Module.finrank_self]
  have := d.j.dim
  have := d.l.dim
  have := d.dim
  omega

private theorem interiorLinear (hd : Generic d) {p : d.X × d.X} (hp : p ∈ doubles d) :
    ∃ l : V d →L[ℝ] ℝ, Function.Bijective ((A d p).prod l) := by
  let T := A d p
  have hs : Function.Surjective T := by
    intro w
    obtain ⟨u,v,e⟩ := hd.2.1 p hp w
    exact ⟨(u,v),e⟩
  have ne : LinearMap.ker T.toLinearMap ≠ ⊥ := by
    intro h
    have a := T.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hs,h,finrank_bot,finrank_top] at a
    have b : Module.finrank ℝ (V d) = Module.finrank ℝ (E d.M.dim) + Module.finrank ℝ ℝ :=
      (dimensions d).trans Module.finrank_prod
    rw [Module.finrank_self] at b
    omega
  obtain ⟨v,hv,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  change T v = 0 at hv
  obtain ⟨l,_,hl⟩ := exists_dual_vector ℝ v (norm_ne_zero_iff.mpr nv)
  have hn : l v ≠ 0 := hl ▸ norm_ne_zero_iff.mpr nv
  have onto : Function.Surjective (T.prod l) := by
    rintro ⟨w,t⟩
    obtain ⟨u,hu⟩ := hs w
    refine ⟨u + ((t - l u) / l v) • v,Prod.ext ?_ ?_⟩
    · change T _ = w
      rw [map_add,map_smul,hu,hv,smul_zero,add_zero]
    · change l _ = t
      rw [map_add,map_smul,smul_eq_mul,div_mul_cancel₀ _ hn]
      abel
  exact ⟨l,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (T.prod l).toLinearMap) (dimensions d)).mpr onto,onto⟩

private theorem faceLinear (hd : Generic d) {x y : d.P} (h : (x,y) ∈ ends d)
    {i : Fin d.X.dim} (hi : i.val + 1 = d.X.dim)
    (hr : ∀ z : E d.X.dim, z ∈ range d.X.model ↔ 0 ≤ z i) :
    let p := (d.j.incl x,d.j.incl y)
    let l : V d →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)
    Function.Bijective ((A d p).prod l) ∧
    ∀ v : V d, A d p v = 0 → l v = 1 → 0 < v.1 i ∧ 0 < v.2 i := by
  intro p l
  let j := Fin.cast d.l.dim.symm (Fin.last d.B.dim)
  have hj : j.val + 1 = d.M.dim := d.l.dim.symm
  have nx := normal d x hi hj
  have ny := normal d y hi hj
  have equal (v : V d) (e : A d p v = 0) :
      D d (d.j.incl x) v.1 = D d (d.j.incl y) v.2 := sub_eq_zero.mp e
  have inj : Function.Injective ((A d p).prod l) := by
    apply (LinearMap.ker_eq_bot (f := ((A d p).prod l).toLinearMap)).mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    have a := equal v (congrArg Prod.fst hv)
    have b : v.1 i = 0 := congrArg Prod.snd hv
    have c : v.2 i = 0 := (ny _).1.mpr (by rw [← a]; exact (nx _).1.mp b)
    obtain ⟨u,hu⟩ := tangent d x hr _ b
    obtain ⟨w,hw⟩ := tangent d y hr _ c
    rw [← hu,← hw,edgeD,edgeD,show d.g y = d.g x from h.2.symm] at a
    have eq : DG d x u = DG d y w := d.l.embedding.1.2 _ a
    have ib := (Intersections.diffLinear_bijective d.dim (DG d x) (DG d y) (hd.1 _ h)).1
    have z : (u,w) = 0 := ib ((sub_eq_zero.mpr eq).trans (map_zero _).symm)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (u,w) = (0,0) from z)
    exact Prod.ext (hu.symm.trans (map_zero _)) (hw.symm.trans (map_zero _))
  refine ⟨⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := ((A d p).prod l).toLinearMap) (dimensions d)).mp inj⟩,?_⟩
  intro v hv e
  have a : 0 < v.1 i := by rw [show v.1 i = 1 from e]; exact zero_lt_one
  exact ⟨a,(ny _).2.mpr (by rw [← equal v hv]; exact (nx _).2.mp a)⟩

private theorem boundary_iff (x : d.X) :
    x ∈ d.X.model.boundary d.X ↔ d.f x ∈ d.M.model.boundary d.M := by
  constructor
  · rw [← d.full]
    rintro ⟨u,rfl⟩
    rw [d.edge]
    obtain ⟨U,_,h⟩ := d.l.face
    exact (show d.l.incl (d.g u) ∈ U ∩ d.M.model.boundary d.M by
      rw [← h]; exact mem_range_self _).2
  · intro h
    by_contra ne
    exact (d.M.model.isInteriorPoint_iff_not_isBoundaryPoint _).mp
      (d.inside ((d.X.model.isInteriorPoint_iff_not_isBoundaryPoint _).mpr ne)) h

private theorem signDepth {γ : ℝ → V d} (l : V d →L[ℝ] ℝ)
    (hc : ContDiffAt ℝ ∞ γ 0) (hz : l (γ 0) = 0) (hp : 0 < l (deriv γ 0)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ l (γ t) ↔ 0 ≤ t := by
  have hd := l.hasFDerivAt.comp_hasDerivAt 0 (hc.differentiableAt (by simp)).hasDerivAt
  have pos : deriv (l ∘ γ) 0 > 0 := by rw [hd.deriv]; exact hp
  filter_upwards [eventually_nhdsWithin_sign_eq_of_deriv_pos pos hz] with t h
  rw [Function.comp_apply,sub_zero] at h
  rw [← sign_nonneg_iff,h,sign_nonneg_iff]

private theorem faceOrdered (hd : Generic d) {x y : d.P} (h : (x,y) ∈ ends d)
    (hp : (d.j.incl x,d.j.incl y) ∈ doubles d) :
    Ordered d (d.j.incl x,d.j.incl y) := by
  let p := (d.j.incl x,d.j.incl y)
  obtain ⟨i,hi,hr⟩ := half (marked d x)
  let l : V d →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)
  let m : V d →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)
  obtain ⟨hb,hs⟩ := faceLinear d hd h hi hr
  obtain ⟨F,hf,hz,df,he⟩ := equation d hp
  obtain ⟨γ,h0,hγ,hinv,ha,hl⟩ := curve l hf hz df hb
  refine transfer d F l γ h0 hγ hinv ?_ he
  have pos := hs _ ha hl
  have c := hγ.self_of_nhds.1
  have e : pair p ∈ terminals d := Or.inr ⟨(x,y),h,rfl⟩
  have a := signDepth d l c (by rw [h0]; exact depthZero (marked d x) hr) pos.1
  have b := signDepth d m c (by rw [h0]; exact depthZero (marked d y) hr) pos.2
  filter_upwards [a,b] with t ht hu
  change (γ t).1 ∈ range d.X.model ∧ (γ t).2 ∈ range d.X.model ↔
    (t ∈ if pair p ∈ terminals d then Ici 0 else univ)
  rw [ite_eq_left e,mem_Ici,hr,hr]
  exact ⟨fun k => ht.mp k.1,fun k => ⟨ht.mpr k,hu.mpr k⟩⟩

theorem ordered : DoubleTraceRegularSpec.ordered := by
  intro d hd
  rintro ⟨x,y⟩ hp
  have e : d.f x = d.f y := hp.2
  have iff : x ∈ d.X.model.boundary d.X ↔ y ∈ d.X.model.boundary d.X := by
    rw [boundary_iff d x,boundary_iff d y,e]
  by_cases hx : x ∈ d.X.model.boundary d.X
  · have hy := iff.mp hx
    rw [← d.full] at hx hy
    obtain ⟨u,rfl⟩ := hx
    obtain ⟨v,rfl⟩ := hy
    rw [d.edge,d.edge] at e
    exact faceOrdered d hd ⟨fun h => hp.1 (congrArg d.j.incl h),d.l.embedding.2.injective e⟩ hp
  have hy := mt iff.mpr hx
  have nt : pair (x,y) ∉ terminals d := by
    rintro (⟨z,_,h⟩|⟨⟨u,v⟩,_,h⟩)
    · rcases same.mp h with h|h
      · exact hp.1 ((congrArg Prod.fst h).symm.trans (congrArg Prod.snd h))
      · exact hp.1 ((congrArg Prod.snd h).symm.trans (congrArg Prod.fst h))
    · rcases same.mp h with h|h
      · exact hx ((show d.j.incl u = x from congrArg Prod.fst h) ▸ marked d u)
      · exact hx ((show d.j.incl v = x from congrArg Prod.snd h) ▸ marked d v)
  obtain ⟨l,hb⟩ := interiorLinear d hd hp
  obtain ⟨F,hf,hz,df,he⟩ := equation d hp
  obtain ⟨γ,h0,hγ,hinv,_⟩ := curve l hf hz df hb
  refine transfer d F l γ h0 hγ hinv ?_ he
  have cx := range_mem_nhds_isInteriorPoint
    ((d.X.model.isInteriorPoint_iff_not_isBoundaryPoint x).mpr hx)
  have cy := range_mem_nhds_isInteriorPoint
    ((d.X.model.isInteriorPoint_iff_not_isBoundaryPoint y).mpr hy)
  have hR : R d ∈ 𝓝 (γ 0) := by rw [h0]; exact prod_mem_nhds cx cy
  filter_upwards [hγ.self_of_nhds.1.continuousAt.preimage_mem_nhds hR] with t ht
  exact iff_of_true ht (by simp [domain,nt])

theorem regular : DoubleTraceRegularSpec.regular :=
  fun d hd p hp => ofOrdered d hp (ordered d hd p hp)

end IndexGeometry.TOP08.DoubleTraceRegular

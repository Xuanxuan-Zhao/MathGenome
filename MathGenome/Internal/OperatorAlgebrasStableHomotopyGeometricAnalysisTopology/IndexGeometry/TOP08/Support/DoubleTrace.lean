import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Intersections
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.DoubleTrace
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.DoubleTraceCoordinates
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.DoubleTraceRegular
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.DoubleTraceParity
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.DoubleTraceIntervals
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCover
import Mathlib.Tactic.Module
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

noncomputable section
namespace IndexGeometry.TOP08.DoubleTrace
open DoubleTraceSpec IntersectionSpec Quadratic IndexGeometry.TOP08.Geometry
open Set Filter JointTopology.Homotopy.HCover.Spec
open scoped Topology ContDiff Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open private same quotientOpen from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.DoubleTraceRegular
open private pairT2 secantExtension from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.DoubleTraceIntervals

/-- Apply the smooth secant extension at the left end of the chord,
with twice the half-width as the step. -/
private theorem extension {n : ℕ} (A : E n → E n) {U : Set (E n)} {c : E n} (v : E n)
    (hu : IsOpen U) (hc : c ∈ U) (ha : ContDiffOn ℝ ∞ A U) :
    ∃ F : E n × ℝ → E n, ContDiffAt ℝ ∞ F (c,0) ∧
      (∀ᶠ x in 𝓝 c, F (x,0) = fderiv ℝ A x v) ∧
      ∀ᶠ p in 𝓝 (c,(0 : ℝ)), (2*p.2) • F p =
        A (p.1 + p.2 • v) - A (p.1 - p.2 • v) := by
  have hA : ∀ᶠ z in 𝓝 c, ContDiffAt ℝ ∞ A z :=
    (hu.eventually_mem hc).mono fun _ h => ha.contDiffAt (hu.mem_nhds h)
  obtain ⟨G,hG,h0,hsec⟩ := secantExtension v hA
  let j : E n × ℝ → (E n × E n) × ℝ := fun p => ((p.1 - p.2 • v,v),2*p.2)
  have hj : ContDiff ℝ ∞ j := by unfold j; fun_prop
  have j0 (x : E n) : j (x,0) = ((x,v),0) := by simp [j]
  rw [← j0 c] at hG hsec
  refine ⟨G ∘ j,hG.comp _ hj.contDiffAt,Eventually.of_forall ?_,?_⟩
  · intro x
    rw [Function.comp_apply,j0,h0]
  · filter_upwards [hj.continuous.continuousAt.eventually hsec] with p hp
    have eq : p.1 - p.2 • v + (2*p.2) • v = p.1 + p.2 • v := by module
    exact hp.trans (by dsimp [j]; rw [eq])

theorem dividedDifference : DoubleTraceSpec.dividedDifference := by
  intro n A U c v hu hc ha L hzero hb
  obtain ⟨F,hF,he,hq⟩ := extension A v hu hc ha
  let a := (c,(0 : ℝ))
  let G : E n × ℝ → E n × ℝ := fun p => (F p,p.2)
  have hG : ContDiffAt ℝ ∞ G a := hF.prodMk contDiffAt_snd
  have h0 : G a = (0,0) := Prod.ext (he.self_of_nhds.trans hzero) rfl
  let B := fderiv ℝ F a
  let H := B.prod (ContinuousLinearMap.snd ℝ (E n) ℝ)
  have hd : HasFDerivAt G H a :=
    (hF.differentiableAt (by simp)).hasFDerivAt.prodMk (hasFDerivAt_snd)
  have restr : ∀ x, B (x,0) = fderiv ℝ L c x := by
    let i := ContinuousLinearMap.inl ℝ (E n) ℝ
    have h : F ∘ i =ᶠ[𝓝 c] L := he
    have h' : HasFDerivAt (F ∘ i) (B.comp i) c :=
      (hF.differentiableAt (by simp)).hasFDerivAt.comp c i.hasFDerivAt
    rw [← h.fderiv_eq, h'.fderiv]
    intro x
    rfl
  have inj : H.toLinearMap.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨x,t⟩ e
    change (B (x,t),t) = (0,0) at e
    obtain ⟨hx,rfl⟩ := Prod.mk.inj e
    rw [restr] at hx
    exact Prod.ext (hb.1 (hx.trans (map_zero _).symm)) rfl
  let e := ContinuousLinearEquiv.ofBijective H inj
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp
      (LinearMap.ker_eq_bot.mp inj)))
  have hd' : HasFDerivAt G (e : _ →L[ℝ] _) a := hd
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let J := hG.localInverse hd' hn
  have hj : ContDiffAt ℝ ∞ J (G a) := hG.to_localInverse hd' hn
  have j0 : J (G a) = a := hG.localInverse_apply_image hd' hn
  have hr : ∀ᶠ y in 𝓝 (G a), G (J y) = y :=
    (hG.hasStrictFDerivAt' hd' hn).eventually_right_inverse
  have hl : ∀ᶠ p in 𝓝 a, J (G p) = p :=
    (hG.hasStrictFDerivAt' hd' hn).eventually_left_inverse
  rw [h0] at hj j0 hr
  let γ : ℝ → E n := fun t => (J (0,t)).1
  have ht : Tendsto (fun p : E n × ℝ => ((0 : E n),p.2)) (𝓝 a) (𝓝 (0,0)) :=
    (continuous_const.prodMk continuous_snd).continuousAt
  refine ⟨F,γ,hF,(hj.comp 0 (contDiffAt_const.prodMk contDiffAt_id)).fst,
    congrArg Prod.fst j0,he,?_⟩
  filter_upwards [hq,hl,ht.eventually hr] with p hp left right
  refine ⟨hp,?_,?_⟩
  · intro h
    have eq : G p = (0,p.2) := Prod.ext h rfl
    rw [eq] at left
    exact (congrArg Prod.fst left).symm
  · intro h
    have eq : p = J (0,p.2) := Prod.ext h (congrArg Prod.snd right).symm
    exact (congrArg F eq).trans (congrArg Prod.fst right)

variable (d : Data)

theorem evenTerm {m : ℕ} (h : Even m) : m • term d 1 1 = 0 := by
  have e := DoubleTraceIntervals.reverseTerm d 1 1
  simp only [inv_one,term,MonoidAlgebra.single_neg,map_neg] at e
  obtain ⟨r,rfl⟩ := h
  rw [add_smul, ← smul_add]
  have h' : -term d 1 1 = term d 1 1 := e
  rw [neg_eq_iff_add_eq_zero.mp h',smul_zero]

theorem representatives (fin : (ends d).Finite) : ∃ r a, Represents d r a := by
  have hl : ∀ p ∈ ends d, ∃ a, label d p a := by
    intro p hp
    apply ExistsUnique.exists
    apply JointTopology.Homotopy.HCover.simplyTransitive
    change down (d.lift _) = down (d.lift _)
    rw [d.covers,d.covers,d.edge,d.edge,hp.2]
  choose! a ha using hl
  let r := fin.toFinset.filter fun p => WellOrderingRel p.1 p.2
  have mem (p) : p ∈ r ↔ p ∈ ends d ∧ WellOrderingRel p.1 p.2 := by simp [r]
  refine ⟨r,a,fun p hp => ⟨((mem p).mp hp).1,ha p ((mem p).mp hp).1⟩,?_⟩
  intro p hp
  have hq : p.swap ∈ ends d := ⟨hp.1.symm,hp.2.symm⟩
  rw [mem,mem,and_iff_right hp,and_iff_right hq]
  exact ⟨fun h => asymm h,fun h =>
    ((trichotomous (r := WellOrderingRel) p.1 p.2).resolve_right
      (not_or.mpr ⟨hp.1,h⟩))⟩

theorem closedPair {X : Type} [TopologicalSpace X] : IsClosedMap (@pair X) := by
  intro s hs
  apply isClosed_coinduced.mpr
  have eq : pair ⁻¹' (pair '' s) = s ∪ Prod.swap ⁻¹' s := by
    ext p
    simp only [mem_preimage,mem_image,same,mem_union]
    grind
  change IsClosed (pair ⁻¹' (pair '' s))
  rw [eq]
  exact hs.union (hs.preimage continuous_swap)

theorem trace_compact : IsCompact (trace d) := by
  let := d.compact
  exact isClosed_closure.isCompact

theorem trace_eq : trace d = pair '' closure (doubles d) := by
  apply Set.Subset.antisymm
  · exact closure_minimal (image_mono subset_closure) (closedPair _ isClosed_closure)
  · exact image_closure_subset_closure_image continuous_quotient_mk'

theorem closure_doubles :
    closure (doubles d) ⊆ doubles d ∪ range (fun x : d.X => (x,x)) := by
  have h : Continuous d.f := d.smooth.continuous
  have hclosed : IsClosed {p : d.X × d.X | d.f p.1 = d.f p.2} :=
    isClosed_eq (h.comp continuous_fst) (h.comp continuous_snd)
  rintro ⟨x,y⟩ hp
  by_cases e : x = y
  · exact Or.inr ⟨x,Prod.ext rfl e⟩
  · exact Or.inl ⟨e,closure_minimal (fun _ h' => h'.2) hclosed hp⟩

private theorem localInjWithin {n m : ℕ} {s : Set (E n)} {x : E n} {f : E n → E m}
    (hs : Convex ℝ s) (hu : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (hf : ContDiffWithinAt ℝ 1 f s x) (hi : Function.Injective (fderivWithin ℝ f s x)) :
    ∃ t ∈ 𝓝[s] x, InjOn f t := by
  obtain ⟨L,hL⟩ := (fderivWithin ℝ f s x).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  let B := L.toContinuousLinearMap
  let g := B ∘ f
  have hg : ContDiffWithinAt ℝ 1 g s x := B.contDiff.comp_contDiffWithinAt hf
  have eg : fderivWithin ℝ g s x = ContinuousLinearMap.id ℝ (E n) := by
    rw [show fderivWithin ℝ g s x = B.comp (fderivWithin ℝ f s x) from
      (B.hasFDerivAt.comp_hasFDerivWithinAt x
        (hf.differentiableWithinAt one_ne_zero).hasFDerivWithinAt).fderivWithin (hu x hx)]
    ext u : 1
    exact DFunLike.congr_fun hL u
  have hcont := hg.continuousWithinAt_fderivWithin hu one_ne_zero hx
  have small : ∀ᶠ y in 𝓝[s] x, ‖fderivWithin ℝ g s y - ContinuousLinearMap.id ℝ (E n)‖ < 1/2 := by
    rw [← eg]
    simpa only [Metric.mem_ball,dist_eq_norm] using
      hcont.eventually (Metric.ball_mem_nhds _ (show (0 : ℝ) < 1/2 by norm_num))
  have hd := hg.eventually (by simp)
  rw [insert_eq_of_mem hx] at hd
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhdsWithin_iff.mp (small.and hd)
  let t := Metric.ball x r ∩ s
  have ht : Convex ℝ t := (convex_ball _ _).inter hs
  refine ⟨t,inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hr)) self_mem_nhdsWithin,?_⟩
  intro y hy z hz eyz
  have h := ht.norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun u h => (((hr' h).2.differentiableWithinAt one_ne_zero).hasFDerivWithinAt.mono
      inter_subset_right)) (fun u h => (hr' h).1.le) hy hz
  have eq : g y = g z := congrArg B eyz
  rw [eq,sub_self,zero_sub,norm_neg,ContinuousLinearMap.id_apply] at h
  exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg _)))).symm

open scoped Manifold

theorem locallyInjective {X M : Space} {f : X → M} (hf : GEO12.Smooth X M f) (x : X)
    (hi : Function.Injective (mfderiv X.model M.model f x)) :
    ∃ t ∈ 𝓝 x, InjOn f t := by
  have hc : ContMDiffAt X.model M.model 1 f x := (hf x).of_le (by simp)
  rw [(hc.mdifferentiableAt one_ne_zero).mfderiv_abuse] at hi
  let e := extChartAt X.model x
  have hr (y : X) : e y ∈ range X.model := ⟨_,rfl⟩
  obtain ⟨t,ht,hinj⟩ := localInjWithin X.model.convex_range X.model.uniqueDiffOn
    (hr x) (contMDiffAt_iff.mp hc).2 hi
  have he : Tendsto e (𝓝 x) (𝓝[range X.model] (e x)) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuousAt_extChartAt x,Eventually.of_forall hr⟩
  refine ⟨e.source ∩ e ⁻¹' t,inter_mem ((isOpen_extChartAt_source x).mem_nhds
    (mem_extChartAt_source x)) (he ht),?_⟩
  intro y hy z hz eq
  apply e.injOn hy.1 hz.1
  apply hinj hy.2 hz.2
  change extChartAt M.model (f x) (f (e.symm (e y))) =
    extChartAt M.model (f x) (f (e.symm (e z)))
  rw [e.left_inv hy.1,e.left_inv hz.1,eq]

theorem trace_subset : trace d ⊆ pair '' doubles d ∪ (fun x => pair (x,x)) '' drops d := by
  rw [trace_eq]
  rintro _ ⟨p,hp,rfl⟩
  rcases closure_doubles d hp with h|⟨x,rfl⟩
  · exact Or.inl ⟨p,h,rfl⟩
  right
  refine ⟨x,?_,rfl⟩
  intro h
  obtain ⟨s,hs,hi⟩ := locallyInjective d.smooth x h
  have hev : ∀ᶠ p : d.X × d.X in 𝓝 (x,x), p.1 ∈ s ∧ p.2 ∈ s :=
    inter_mem (continuousAt_fst.preimage_mem_nhds hs) (continuousAt_snd.preimage_mem_nhds hs)
  obtain ⟨q,hq,h1,h2⟩ := ((mem_closure_iff_frequently.mp hp).and_eventually hev).exists
  exact hq.1 (hi h1 h2 hq.2)

/-- A parametrisation which exhausts the doubles near a diagonal point
gives a chart on the closure. Compact subarcs rule out extra limit points. -/
theorem terminalChart {x : d.X} (hx : x ∈ drops d) (a : ℝ → d.X × d.X)
    (ha : a 0 = (x,x)) (hc : ∀ᶠ t in 𝓝 (0 : ℝ), ContinuousAt a t)
    (hd : ∀ᶠ t in 𝓝[>] (0 : ℝ), a t ∈ doubles d)
    (hi : ∀ᶠ t in 𝓝[≥] (0 : ℝ), d.lift (a t).1 = d.lift (a t).2)
    (hcoord : ∃ r : Pair d.X → ℝ, ∀ᶠ t in 𝓝[≥] (0 : ℝ), r (pair (a t)) = t)
    (hall : ∀ U ∈ 𝓝[≥] (0 : ℝ), ∀ᶠ p in 𝓝 (x,x), p ∈ doubles d →
      pair p ∈ (pair ∘ a) '' U) :
    pair (x,x) ∈ trace d ∧ Chart d (pair (x,x)) := by
  let : T2Space (Pair d.X) := pairT2 _
  have hp : Continuous (@pair d.X) := continuous_quotient_mk'
  have hz : pair (x,x) ∈ trace d := by
    rw [← ha]
    apply mem_closure_of_tendsto (f := pair ∘ a) (b := 𝓝[>] (0 : ℝ))
    · exact (hp.continuousAt.comp hc.self_of_nhds).continuousWithinAt
    · exact hd.mono fun t ht => ⟨_,ht,rfl⟩
  refine ⟨hz,a,by rw [ha],?_⟩
  have he : pair (x,x) ∈ terminals d := Or.inl ⟨x,hx,rfl⟩
  simp only [ite_eq_left he]
  obtain ⟨r,hr⟩ := hcoord
  have hd' : ∀ᶠ t in 𝓝[≥] (0 : ℝ), t ≠ 0 → a t ∈ doubles d := by
    obtain ⟨V,hV,h⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hd
    filter_upwards [mem_nhdsWithin_of_mem_nhds hV,self_mem_nhdsWithin] with t ht ht' hne
    exact h ⟨ht,lt_of_le_of_ne ht' (Ne.symm hne)⟩
  obtain ⟨b,hb,sub⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp
    ((hc.filter_mono nhdsWithin_le_nhds).and (hd'.and (hi.and hr)))
  obtain ⟨c,hc0,hcb⟩ := exists_between (show 0 < b from hb)
  let U := Icc (0 : ℝ) c
  have hu : U ∈ 𝓝[≥] (0 : ℝ) := Icc_mem_nhdsGE hc0
  have h (t) (ht : t ∈ U) := sub (show t ∈ Ico 0 b from ⟨ht.1,ht.2.trans_lt hcb⟩)
  have ca : ContinuousOn a U := fun t ht => (h t ht).1.continuousWithinAt
  have cp := hp.comp_continuousOn ca
  refine ⟨U,hu,ca,(cp.domRestrict.isClosedEmbedding ?_).isEmbedding,?_,?_,
    fun t ht => (h t ht).2.1,fun _ t ht => (h t ht).2.2.1⟩
  · intro t u e
    exact Subtype.ext (((h t t.property).2.2.2).symm.trans
      ((congrArg r e).trans (h u u.property).2.2.2))
  · obtain ⟨V,hV,hopen,hxV⟩ := mem_nhds_iff.mp (hall U hu)
    have ho := quotientOpen.isOpenMap V hopen
    refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨_,ho.mem_nhds (mem_image_of_mem _ hxV),ho.inter_closure.trans
        (closure_minimal ?_ (isCompact_Icc.image_of_continuousOn cp).isClosed)⟩
    rintro _ ⟨⟨p,hp',rfl⟩,⟨q,hq,eq⟩⟩
    apply hV hp'
    rcases same.mp eq with rfl|rfl
    · exact hq
    · exact ⟨hq.1.symm,hq.2.symm⟩
  · rintro _ ⟨t,ht,rfl⟩
    by_cases e : t = 0
    · simpa [e,ha] using hz
    · exact subset_closure ⟨_,(h t ht).2.1 e,rfl⟩

open private blockSwap from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Intersections

theorem reversal : DoubleTraceSpec.reversal := by
  intro d hd p hp a ha
  have hw : weight d p.swap = -weight d p := by
    unfold weight
    simp only [Prod.fst_swap,Prod.snd_swap,← hp.2,
      blockSwap d.dim (DG d p.1) (DG d p.2),d.odd.neg_one_pow,neg_one_mul]
    rcases lt_or_gt_of_ne (hd.1 p hp) with h|h
    · rw [sign,sign,ite_eq_left (neg_pos.mpr h),ite_eq_right h.not_gt]
      ring
    · rw [sign,sign,ite_eq_right (not_lt.mpr (neg_nonpos.mpr h.le)),ite_eq_left h]
      ring
  refine ⟨?_,hw,hw.symm ▸ ?_⟩
  · unfold label at *
    simp only [Prod.fst_swap,Prod.snd_swap,← ha]
    exact JointTopology.Homotopy.HCover.prepend_cancel _ _
  · exact DoubleTraceIntervals.reverseTerm d a _

theorem finiteEnds (hd : Generic d) : (ends d).Finite := by
  let := d.compact
  let : CompactSpace d.P := (show Topology.IsClosedEmbedding d.j.incl from
    ⟨d.j.embedding.2,by rw [d.full]; exact d.X.model.isClosed_boundary (n := ∞) (by simp)⟩).compactSpace
  let e := fun x : d.P => extChartAt d.P.model x
  let F := fun x => writtenInExtChartAt d.P.model d.B.model x d.g
  have coord (x : d.P) : ContDiffAt ℝ 1 (F x) (e x x) ∧
      fderiv ℝ (F x) (e x x) = DG d x := by
    have c : ContMDiffAt d.P.model d.B.model 1 d.g x := (d.immersion.1 x).of_le (by simp)
    have hx : d.P.model.IsInteriorPoint x := by
      apply (d.P.model.isInteriorPoint_iff_not_isBoundaryPoint x).mpr
      change x ∉ d.P.model.boundary d.P
      simp [d.j.noBoundary]
    have hr := range_mem_nhds_isInteriorPoint hx
    refine ⟨(contMDiffAt_iff.mp c).2.contDiffAt hr,?_⟩
    have he := (c.mdifferentiableAt one_ne_zero).mfderiv_abuse
    rw [fderivWithin_of_mem_nhds hr] at he
    exact he.symm
  have eval (x y : d.P) (hy : y ∈ (e x).source) :
      F x (e x y) = extChartAt d.B.model (d.g x) (d.g y) := by
    change extChartAt d.B.model (d.g x) (d.g ((e x).symm (e x y))) = _
    rw [(e x).left_inv hy]
  apply Intersections.finiteIsolated
  rintro ⟨x,y⟩
  by_cases eq : x = y
  · subst y
    obtain ⟨s,hs,hi⟩ := locallyInjective d.immersion.1 x (d.immersion.2 x)
    filter_upwards [continuousAt_fst.preimage_mem_nhds hs,
      continuousAt_snd.preimage_mem_nhds hs] with p h k hp
    exact (hp.1 (hi h k hp.2)).elim
  by_cases h : d.g x = d.g y
  · have hx : x ∈ (e x).source := mem_extChartAt_source x
    have hy : y ∈ (e y).source := mem_extChartAt_source y
    have det := hd.1 (x,y) ⟨eq,h⟩
    change (block d.dim (DG d x) (DG d y)).det ≠ 0 at det
    rw [← (coord x).2,← (coord y).2] at det
    have iso := Intersections.isolatedPair d.dim (coord x).1 (coord y).1
      (by rw [eval x x hx,eval y y hy,h]) det
    have ce : ContinuousAt (fun p : d.P × d.P => (e x p.1,e y p.2)) (x,y) :=
      ((continuousAt_extChartAt x).comp (f := Prod.fst) continuousAt_fst).prodMk
        ((continuousAt_extChartAt y).comp (f := Prod.snd) continuousAt_snd)
    filter_upwards [ce.eventually iso,
      continuousAt_fst.preimage_mem_nhds ((isOpen_extChartAt_source x).mem_nhds hx),
      continuousAt_snd.preimage_mem_nhds ((isOpen_extChartAt_source y).mem_nhds hy)]
      with p he h1 h2 hp
    have hp' : (e x p.1,e y p.2) = (e x x,e y y) :=
      he (by rw [eval _ _ h1,eval _ _ h2,h,hp.2])
    exact Prod.ext ((e x).injOn h1 hx (congrArg Prod.fst hp'))
      ((e y).injOn h2 hy (congrArg Prod.snd hp'))
  · have hc := d.immersion.1.continuous
    have cl := isClosed_eq (hc.comp (continuous_fst (Y := d.P))) (hc.comp continuous_snd)
    filter_upwards [cl.isOpen_compl.mem_nhds (show (x,y) ∈ _ from h)] with p he hp
    exact (he hp.2).elim

/-- Local calculation in the coordinates (y,s) of the paper. The projection
to the y coordinates has kernel spanned by v. -/
theorem adaptedChart {x : d.X} (hx : x ∈ drops d) {n : ℕ}
    (e : OpenPartialHomeomorph d.X (E n)) (hex : x ∈ e.source)
    (v : E n) (l : E n →L[ℝ] ℝ) (hl : l v = 1)
    (A : E n → E n) (U : Set (E n)) (hu : IsOpen U) (hc : e x ∈ U)
    (ha : ContDiffOn ℝ ∞ A U)
    (hz : fderiv ℝ A (e x) v = 0)
    (hb : Function.Bijective (fderiv ℝ (fun y => fderiv ℝ A y v) (e x)))
    (he : ∀ᶠ p : d.X × d.X in 𝓝 (x,x),
      d.f p.1 = d.f p.2 ↔ (∃ t : ℝ, e p.1 - e p.2 = t • v) ∧ A (e p.1) = A (e p.2)) :
    pair (x,x) ∈ trace d ∧ Chart d (pair (x,x)) := by
  obtain ⟨F,γ,_,hγ,h0,_,hf⟩ := dividedDifference n A U (e x) v hu hc ha hz hb
  let z := fun t : ℝ => (γ t + t • v,γ t - t • v)
  let a := fun t => (e.symm (z t).1,e.symm (z t).2)
  let δ := fun p : d.X × d.X => l (e p.1 - e p.2) / 2
  let m := fun p : d.X × d.X => (2 : ℝ)⁻¹ • (e p.1 + e p.2)
  have a0 : a 0 = (x,x) := by simp [a,z,h0,e.left_inv hex]
  have z0 : z 0 = (e x,e x) := by simp [z,h0]
  have zc : ∀ᶠ t in 𝓝 (0 : ℝ), ContinuousAt z t := by
    filter_upwards [(hγ.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)] with t h
    exact (h.continuousAt.add (continuousAt_id.smul continuousAt_const)).prodMk
      (h.continuousAt.sub (continuousAt_id.smul continuousAt_const))
  have zt : ∀ᶠ t in 𝓝 (0 : ℝ), (z t).1 ∈ e.target ∧ (z t).2 ∈ e.target := by
    have ht := e.open_target.mem_nhds (e.map_source hex)
    refine zc.self_of_nhds.eventually (p := fun p => p.1 ∈ e.target ∧ p.2 ∈ e.target) ?_
    rw [z0]
    exact inter_mem (continuousAt_fst.preimage_mem_nhds ht) (continuousAt_snd.preimage_mem_nhds ht)
  have ac : ∀ᶠ t in 𝓝 (0 : ℝ), ContinuousAt a t := by
    filter_upwards [zc,zt] with t h ht
    exact ((e.symm.continuousAt ht.1).comp (f := fun s => (z s).1) h.fst).prodMk
      ((e.symm.continuousAt ht.2).comp (f := fun s => (z s).2) h.snd)
  have at0 : Tendsto a (𝓝 0) (𝓝 (x,x)) := a0 ▸ (show Tendsto a (𝓝 0) (𝓝 (a 0)) from ac.self_of_nhds)
  have param : ∀ᶠ t in 𝓝 (0 : ℝ), δ (a t) = t := by
    filter_upwards [zt] with t ht
    simp [δ,a,e.right_inv ht.1,e.right_inv ht.2,z,hl]
  have fg : Tendsto (fun t => (γ t,t)) (𝓝 0) (𝓝 (e x,(0 : ℝ))) := by
    rw [← h0]
    exact hγ.continuousAt.prodMk_nhds tendsto_id
  have good : ∀ᶠ t in 𝓝 (0 : ℝ), d.f (a t).1 = d.f (a t).2 := by
    filter_upwards [at0.eventually he,zt,fg.eventually hf] with t h ht ht'
    apply h.mpr
    simp only [a,e.right_inv ht.1,e.right_inv ht.2]
    refine ⟨⟨2*t,by dsimp [z]; module⟩,sub_eq_zero.mp ?_⟩
    exact ht'.1.symm.trans (by rw [ht'.2.mpr rfl,smul_zero])
  have hd : ∀ᶠ t in 𝓝[>] (0 : ℝ), a t ∈ doubles d := by
    filter_upwards [good.filter_mono nhdsWithin_le_nhds,param.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t h ht hpos
    refine ⟨fun eq => ?_,h⟩
    have : δ (a t) = 0 := by unfold δ; rw [eq]; simp
    exact (ne_of_gt hpos) (ht.symm.trans this)
  have lab := DoubleTraceIntervals.localLabel d (x,x) 1 (JointTopology.Homotopy.HCover.prepend_one _)
  apply terminalChart d hx a a0 ac hd
  · apply Eventually.filter_mono nhdsWithin_le_nhds
    filter_upwards [at0.eventually lab,good] with t ht h
    exact ((JointTopology.Homotopy.HCover.prepend_one _).symm.trans (ht h)).symm
  · let r : Pair d.X → ℝ := Quotient.lift (fun p => |δ p|) (by
      intro p q h
      rcases same.mp (Quotient.sound h : pair p = pair q) with rfl|rfl
      · rfl
      · simp only [δ,Prod.fst_swap,Prod.snd_swap]
        rw [← neg_sub (e q.1) (e q.2),map_neg,neg_div,abs_neg])
    refine ⟨r,?_⟩
    filter_upwards [param.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hpos
    exact (congrArg abs ht).trans (abs_of_nonneg hpos)
  intro V hV
  have ec := e.continuousAt hex
  have cx := ec.comp (x := (x,x)) (f := Prod.fst) continuousAt_fst
  have cy := ec.comp (x := (x,x)) (f := Prod.snd) continuousAt_snd
  have dc : ContinuousAt δ (x,x) := (l.continuous.continuousAt.comp (cx.sub cy)).div_const 2
  have mc : ContinuousAt m (x,x) := (continuousAt_const (y := (2 : ℝ)⁻¹)).smul (cx.add cy)
  have dt : Tendsto δ (𝓝 (x,x)) (𝓝 0) := by simpa [δ] using dc.tendsto
  have mt : Tendsto m (𝓝 (x,x)) (𝓝 (e x)) := by
    have eq : m (x,x) = e x := by dsimp [m]; module
    exact eq ▸ mc.tendsto
  have solve : ∀ᶠ p in 𝓝 (x,x), p ∈ doubles d → p = a (δ p) := by
    filter_upwards [he,(mt.prodMk_nhds dt).eventually hf,
      continuousAt_fst.preimage_mem_nhds (e.open_source.mem_nhds hex),
      continuousAt_snd.preimage_mem_nhds (e.open_source.mem_nhds hex)] with p h hp h1 h2 hD
    obtain ⟨⟨t,ht⟩,hA⟩ := h.mp hD.2
    have eq : δ p = t/2 := by unfold δ; rw [ht,map_smul,hl,smul_eq_mul,mul_one]
    have H : e p.1 - e p.2 = (2 * δ p) • v := by rw [ht,eq]; ring_nf
    have H1 : m p + δ p • v = e p.1 := by
      have h' : δ p • v = (2 : ℝ)⁻¹ • (e p.1 - e p.2) := by rw [H]; module
      rw [h']; dsimp [m]; module
    have H2 : m p - δ p • v = e p.2 := by
      have h' : δ p • v = (2 : ℝ)⁻¹ • (e p.1 - e p.2) := by rw [H]; module
      rw [h']; dsimp [m]; module
    have hn : δ p ≠ 0 := by
      intro h'
      rw [h',zero_smul,add_zero] at H1
      rw [h',zero_smul,sub_zero] at H2
      exact hD.1 (e.injOn h1 h2 (H1.symm.trans H2))
    have hh := hp.1
    rw [H1,H2,hA,sub_self] at hh
    have hsol : m p = γ (δ p) := hp.2.mp ((smul_eq_zero.mp hh).resolve_left (by positivity))
    simp [a,z,← hsol,H1,H2,e.left_inv h1,e.left_inv h2]
  have tv : Tendsto (fun p => |δ p|) (𝓝 (x,x)) (𝓝[≥] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using dt.abs,Eventually.of_forall fun p => show 0 ≤ |δ p| from abs_nonneg _⟩
  have ts : Tendsto Prod.swap (𝓝 (x,x)) (𝓝 (x,x)) := continuous_swap.continuousAt
  filter_upwards [solve,ts.eventually solve,tv hV] with p hp hq hv hD
  refine ⟨|δ p|,hv,?_⟩
  rcases le_total 0 (δ p) with h|h
  · rw [abs_of_nonneg h]
    exact congrArg pair (hp hD).symm
  · have eq : δ p.swap = -δ p := by simp [δ]; ring
    rw [abs_of_nonpos h,← eq]
    exact same.mpr (Or.inr (hq ⟨hD.1.symm,hD.2.symm⟩).symm)

theorem orderIndependent (hd : Generic d) {r s a b}
    (hr : Represents d r a) (hs : Represents d s b) :
    total d r a = total d s b := by
  have flip {p : d.P × d.P} (h : p ∈ ends d) : p.swap ∈ ends d := ⟨h.1.symm,h.2.symm⟩
  have unique {p : d.P × d.P} {g h} (hg : label d p g) (hh : label d p h) : g = h := by
    apply (JointTopology.Homotopy.HCover.simplyTransitive
      (d.lift (d.j.incl p.2)) (d.lift (d.j.incl p.1)) ?_).unique hg hh
    have hhg := congrArg (@down d.M d.b) (show prepend g (d.lift (d.j.incl p.2)) = _ from hg)
    exact hhg
  let j := fun p : d.P × d.P => if p ∈ s then p else p.swap
  have jf (p) (hp : p ∈ ends d) : j p.swap = j p := by
    by_cases h : p ∈ s
    · simp [j,h,(hs.2 p hp).mp h]
    · have h' : p.swap ∈ s := by_contra fun hn => h ((hs.2 p hp).mpr hn)
      simp [j,h,h']
  unfold total
  apply Finset.sum_bij (fun p _ => j p)
  · intro p hp
    have h := hs.2 p (hr.1 p hp).1
    unfold j
    split <;> tauto
  · intro p hp q hq h
    have ne := (hr.2 p (hr.1 p hp).1).mp hp
    unfold j at h
    split_ifs at h <;> grind [Prod.swap_swap]
  · intro q hq
    have he := (hs.1 q hq).1
    by_cases h : q ∈ r
    · exact ⟨q,h,by simp [j,hq]⟩
    · exact ⟨q.swap,(hr.2 _ (flip he)).mpr (by simpa using h),by rw [jf q he]; simp [j,hq]⟩
  · intro p hp
    obtain ⟨he,ha⟩ := hr.1 p hp
    by_cases h : p ∈ s
    · simp [j,h,unique ha (hs.1 p h).2]
    · have h' : p.swap ∈ s := by_contra fun hn => h ((hs.2 p he).mpr hn)
      obtain ⟨hl,_,eq⟩ := reversal d hd p he _ ha
      simpa only [j,ite_eq_right h,unique (hs.1 p.swap h').2 hl] using eq.symm

theorem diagonal_iff (x : d.X) (h : ∀ y ∈ drops d, pair (y,y) ∈ trace d) :
    pair (x,x) ∈ trace d ↔ x ∈ drops d := by
  refine ⟨fun hx => ?_,h x⟩
  rcases trace_subset d hx with ⟨p,hp,e⟩|⟨y,hy,e⟩
  · have eq : p = (x,x) := (same.mp e).elim id id
    exact (hp.1 (congrArg Prod.fst eq |>.trans (congrArg Prod.snd eq).symm)).elim
  · have eq : (y,y) = (x,x) := (same.mp e).elim id id
    exact (show y = x from congrArg Prod.fst eq) ▸ hy

theorem finiteDropsOfCharts
    (h : ∀ x ∈ drops d, pair (x,x) ∈ trace d ∧ Chart d (pair (x,x))) :
    (drops d).Finite := by
  let := d.compact
  let δ := fun x : d.X => pair (x,x)
  have cd : Continuous δ := continuous_quotient_mk'.comp (continuous_id.prodMk continuous_id)
  have iff' (x) := diagonal_iff d x (fun y hy => (h y hy).1)
  apply Intersections.finiteIsolated
  intro x
  by_cases hx : x ∈ drops d
  · obtain ⟨a,ha,U,_,_,_,hu,_hsub,hd,_⟩ := (h x hx).2
    obtain ⟨V,hV,sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hu
    filter_upwards [cd.continuousAt.preimage_mem_nhds (show V ∈ 𝓝 (δ x) from hV)] with y hy hyd
    obtain ⟨t,ht,eq⟩ := sub ⟨hy,(iff' y).mpr hyd⟩
    have he : a t = (y,y) := (same.mp eq).elim id id
    by_cases h0 : t = 0
    · subst t
      rw [he] at ha
      exact congrArg Prod.fst (show (y,y) = (x,x) from (same.mp ha).elim id id)
    · exact ((hd t ht h0).1 ((congrArg Prod.fst he).trans (congrArg Prod.snd he).symm)).elim
  · have hn : δ x ∈ (trace d)ᶜ := mt (iff' x).mp hx
    filter_upwards [cd.continuousAt.preimage_mem_nhds
      (isClosed_closure.isOpen_compl.mem_nhds hn)] with y hy hyd
    exact (hy ((iff' y).mpr hyd)).elim

theorem compactificationOfCharts
    (diagonal : ∀ d : Data, Generic d → ∀ x ∈ drops d,
      pair (x,x) ∈ trace d ∧ Chart d (pair (x,x)))
    (regular : ∀ d : Data, Generic d → ∀ p ∈ doubles d, Chart d (pair p)) :
    DoubleTraceSpec.compactification := by
  intro d hd
  have h := diagonal d hd
  refine ⟨finiteDropsOfCharts d h,finiteEnds d hd,trace_compact d,
    Subset.antisymm (trace_subset d) ?_,?_⟩
  · exact union_subset subset_closure (image_subset_iff.mpr fun x hx => (h x hx).1)
  · intro z hz
    rcases trace_subset d hz with ⟨p,hp,rfl⟩|⟨x,hx,rfl⟩
    · exact regular d hd p hp
    · exact (h x hx).2

/-- Count an interval once from each endpoint, in the quotient where
the sign of a rank endpoint does not matter. -/
theorem boundaryOfPairing
    (compact : DoubleTraceSpec.compactification)
    (par : DoubleTraceSpec.parity)
    (intervals : ∀ d : Data, Generic d →
      ∀ (fin : (drops d).Finite) r a, Represents d r a →
      let S := r.disjSum fin.toFinset
      let w := Sum.elim (fun p => term d (a p) (weight d p)) (fun _ : d.X => term d 1 1)
      ∃ τ : (d.P × d.P ⊕ d.X) → (d.P × d.P ⊕ d.X),
        ∀ p ∈ S, τ p ∈ S ∧ τ (τ p) = p ∧ τ p ≠ p ∧ w (τ p) = -w p) :
    DoubleTraceSpec.boundary := by
  intro d hd
  have fin := (compact d hd).1
  refine ⟨representatives d (finiteEnds d hd),?_⟩
  intro r a hr
  let S := r.disjSum fin.toFinset
  let w := Sum.elim (fun p => term d (a p) (weight d p)) (fun _ : d.X => term d 1 1)
  obtain ⟨τ,h⟩ := intervals d hd fin r a hr
  have sum : ∑ p ∈ S, w p = 0 := by
    apply Finset.sum_involution (fun p _ => τ p)
    · intro p hp
      exact add_eq_zero_iff_eq_neg.mpr (neg_eq_iff_eq_neg.mp (h p hp).2.2.2.symm)
    · exact fun p hp _ => (h p hp).2.2.1
    · exact fun p hp => (h p hp).1
    · exact fun p hp => (h p hp).2.1
  have eq : total d r a + (drops d).ncard • term d 1 1 = 0 := by
    rw [Set.ncard_eq_toFinset_card _ fin]
    simpa only [S,w,Finset.sum_disjSum,Sum.elim_inl,Sum.elim_inr,Finset.sum_const,total] using sum
  refine ⟨eq,fun hmono => ?_⟩
  rw [evenTerm d (par d hd hmono),add_zero] at eq
  exact eq

/-- At a defect, adapted coordinates reduce the equal-image test to the
symmetric divided difference. Ordering by positive half-width fixes
one representative of each nearby unordered double. -/
theorem diagonalChart (hd : Generic d) (x : d.X) (hx : x ∈ drops d) :
    pair (x,x) ∈ trace d ∧ Chart d (pair (x,x)) := by
  obtain ⟨_,e,hex,v,l,hl,A,U,hu,hc,ha,hz,hb,he⟩ := coordinates d hd x hx
  exact adaptedChart d hx e hex v l hl A U hu hc ha hz hb he

theorem compactification : DoubleTraceSpec.compactification :=
  compactificationOfCharts diagonalChart DoubleTraceRegular.regular

open scoped unitInterval in
/-- The entire component incident at a rank drop is an embedded interval.
A continuous ordering carries the identity label throughout that interval. -/
theorem terminalInterval (hd : Generic d) {x : d.X} (hx : x ∈ drops d) :
    ∃ (s : DoubleTraceIntervals.Segment d (pair (x,x))) (a : I → d.X × d.X),
      Continuous a ∧ a 0 = (x,x) ∧ (∀ t, pair (a t) = s.c t) ∧
      (∀ t ∈ Ioo (0 : I) 1, a t ∈ doubles d) ∧
      ∀ t, d.lift (a t).1 = d.lift (a t).2 := by
  have ht : pair (x,x) ∈ terminals d := Or.inl ⟨x,hx,rfl⟩
  obtain ⟨s⟩ := DoubleTraceIntervals.segments compactification d hd _ ht
  have mem (t : I) : s.c t ∈ trace d :=
    connectedComponentIn_subset _ _ (by rw [← s.component]; exact mem_range_self t)
  obtain ⟨a,ca,ha⟩ := DoubleTraceIntervals.orderPath
    (compactification d hd).2.2.2.2 s.c s.emb.continuous mem
  have a0 : a 0 = (x,x) := (same.mp ((ha 0).trans s.start)).elim id id
  have eq (t : I) : d.f (a t).1 = d.f (a t).2 :=
    DoubleTraceIntervals.traceEquality compactification hd (by rw [ha]; exact mem t)
  refine ⟨s,a,ca,a0,ha,?_,?_⟩
  · intro t h
    refine ⟨fun e => ?_,eq t⟩
    have he : s.c t = pair ((a t).1,(a t).1) := by rw [← ha]; exact congrArg pair (Prod.ext rfl e.symm)
    have hdrop := (diagonal_iff d (a t).1 (fun y hy => (diagonalChart d hd y hy).1)).mp
      (he ▸ mem t)
    exact (s.only t (Or.inl ⟨_,hdrop,he.symm⟩)).elim h.1.ne' h.2.ne
  · intro t
    obtain ⟨g,h0,hg⟩ := DoubleTraceIntervals.commonLabel d a ca eq 0 t
    rw [a0] at h0
    have one : g = 1 := (JointTopology.Homotopy.HCover.simplyTransitive
      (d.lift x) (d.lift x) rfl).unique h0 (JointTopology.Homotopy.HCover.prepend_one _)
    rw [one] at hg
    exact hg.symm.trans (JointTopology.Homotopy.HCover.prepend_one _)

theorem parity : DoubleTraceSpec.parity :=
  DoubleTraceParity.parity compactification

/-- The signed boundary includes one copy of [1] at every defect.
An extending monomorphism makes their sum zero in the odd quotient. -/
theorem boundary : DoubleTraceSpec.boundary :=
  boundaryOfPairing compactification parity
    (DoubleTraceIntervals.intervals compactification reversal)

/-! ### Application to a family

Use the map (t,x) ↦ (t,u_t(x)) into the cylinder on the interior of
the target. The common theorem already applies directly to a punctured
sphere with product collars. Here we give the spatial tests and the
change of labels needed in the cylinder formulation. -/

/-- Apply a change of deck labels, for example the homomorphism induced
by projection of the target cylinder onto its spatial factor. -/
def changeLabels {G H : Type} [Group G] [Group H] (k : ℕ) (φ : G →* H) :
    Q G k →+ Q H k := by
  let T := MonoidAlgebra.mapDomainRingHom ℤ φ
  have single (g : G) (z : ℤ) : T (MonoidAlgebra.single g z) =
      MonoidAlgebra.single (φ g) z := MonoidAlgebra.mapDomain_single
  have comm (x : Lambda G) : T (bar x) = bar (T x) := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add,ha,hb]
    | single g z => rw [bar_single,single,single,bar_single,map_inv]
  refine QuotientAddGroup.lift _ ((project k).comp T.toAddMonoidHom)
    (AddSubgroup.closure_le _ |>.mpr ?_)
  rintro _ ⟨x,rfl⟩
  change project k (T (x - epsilon G k * bar x)) = 0
  rw [map_sub,map_mul,comm,epsilon,map_pow,map_neg,map_one]
  exact (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure ⟨T x,rfl⟩)

theorem changeLabels_term {H : Type} [Group H] (φ : P202Specs.Topology.Pi1 d.M d.b →* H)
    (a : P202Specs.Topology.Pi1 d.M d.b) (z : ℤ) :
    changeLabels d.P.dim φ (term d a z) = project d.P.dim (MonoidAlgebra.single (φ a) z) := by
  change project d.P.dim (MonoidAlgebra.mapDomain φ (MonoidAlgebra.single a z)) = _
  rw [MonoidAlgebra.mapDomain_single]

open private secondWithin from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.DoubleTraceCoordinates

/-- The second derivative in fixed charts. Its value on a kernel vector
is used only modulo the range of the first derivative. -/
abbrev second (x : d.X) :=
  fderiv ℝ (fderiv ℝ (writtenInExtChartAt d.X.model d.M.model x d.f))
    (extChartAt d.X.model x x)

/-- Checking the rank stratum on one generator of the kernel suffices. -/
theorem rankTest (x : d.X) (hi : d.X.model.IsInteriorPoint x)
    (v : E d.X.dim) (hne : v ≠ 0) (hv : D d x v = 0)
    (span : ∀ w, D d x w = 0 → ∃ a : ℝ, a • v = w)
    (onto : ∀ y, ∃ u w, second d x u v + D d x w = y) :
    Module.finrank ℝ (LinearMap.ker (D d x).toLinearMap) = 1 ∧
    Function.Surjective (JetSpec.rankD (P := fun _ : Fin 1 => d.X) (M := d.M)
      (b := false) (fun _ p => d.f p.2) 0 0 x) := by
  let K := LinearMap.ker (D d x).toLinearMap
  let k : K := ⟨v,hv⟩
  have gen (w : K) : ∃ a : ℝ, a • k = w := by
    obtain ⟨a,h⟩ := span w w.property
    exact ⟨a,Subtype.ext h⟩
  refine ⟨finrank_eq_one_iff'.mpr ⟨k,fun h => hne (congrArg Subtype.val h),gen⟩,?_⟩
  intro N
  let R := LinearMap.range (D d x).toLinearMap
  obtain ⟨y,hy⟩ := R.mkQ_surjective (N k)
  obtain ⟨u,w,hw⟩ := onto y
  refine ⟨(0,u),?_⟩
  apply LinearMap.ext
  intro l
  obtain ⟨a,rfl⟩ := gen l
  rw [map_smul,map_smul]
  apply congrArg (a • ·)
  let F := writtenInExtChartAt d.X.model d.M.model x d.f
  let c := extChartAt d.X.model x x
  have hr := range_mem_nhds_isInteriorPoint hi
  have hf : ContDiffAt ℝ ∞ F c := (contMDiffAt_iff.mp (d.smooth x)).2.contDiffAt hr
  change R.mkQ (fderivWithin ℝ (fun p : JetSpec.Time false × E d.X.dim =>
    fderivWithin ℝ F (range d.X.model) p.2)
    (JetSpec.cube false ×ˢ range d.X.model) (0,c) (0,u) v) = N k
  rw [secondWithin F c _ hr hf,← hy,← hw,map_add,
    (show R.mkQ (D d x w) = 0 from (Submodule.Quotient.mk_eq_zero R).mpr ⟨w,rfl⟩),add_zero]

/-- In a time-preserving track the spatial test suffices for both
multijet conditions. The two source velocities in the double test have
a shared time component. In the rank test only spatial right-hand sides
are needed, and the centre of the secant is free to vary in time. -/
theorem genericOfSpatial (he : Extends d)
    (dt : d.X → E d.X.dim →L[ℝ] ℝ) (ds : d.M → E d.M.dim →L[ℝ] ℝ)
    (time : ∀ x, ∃ t, dt x t = 1) (clock : ∀ x v, ds (d.f x) (D d x v) = dt x v)
    (edge : ∀ p ∈ ends d, (block d.dim (DG d p.1) (DG d p.2)).det ≠ 0)
    (pairTest : ∀ p ∈ doubles d, ∀ y, ds (d.f p.1) y = 0 →
      ∃ u v, dt p.1 u = dt p.2 v ∧ D d p.1 u - D d p.2 v = y)
    (rank : ∀ x v, v ≠ 0 → dt x v = 0 → D d x v = 0 →
      (∀ w, dt x w = 0 → D d x w = 0 → ∃ a : ℝ, a • v = w) ∧
      ∀ y, ds (d.f x) y = 0 → ∃ u w, second d x u v + D d x w = y) :
    Generic d := by
  have split (x : d.X) (y : E d.M.dim) :
      ∃ z t, ds (d.f x) z = 0 ∧ z + D d x t = y := by
    obtain ⟨t,ht⟩ := time x
    let w := ds (d.f x) y • t
    exact ⟨y - D d x w,w,by rw [map_sub,clock]; simp [w,ht],sub_add_cancel _ _⟩
  refine ⟨edge,?_,?_⟩
  · intro p hp y
    obtain ⟨z,t,hz,h⟩ := split p.1 y
    obtain ⟨u,v,_,eq⟩ := pairTest p hp z hz
    exact ⟨u+t,v,by rw [map_add,← h,← eq]; abel⟩
  · intro x hx
    have drop : ¬Function.Injective (D d x) := hx
    rw [injective_iff_map_eq_zero] at drop
    push Not at drop
    obtain ⟨v,hv,hne⟩ := drop
    have kernel (w) (hw : D d x w = 0) : dt x w = 0 := by rw [← clock,hw,map_zero]
    obtain ⟨gen,test⟩ := rank x v hne (kernel v hv) hv
    refine rankTest d x (DoubleTraceParity.interior d he hx) v hne hv
      (fun w hw => gen w (kernel w hw) hw) ?_
    intro y
    obtain ⟨z,t,hz,h⟩ := split x y
    obtain ⟨u,w,eq⟩ := test z hz
    exact ⟨u,w+t,by rw [map_add,← add_assoc,eq,h]⟩

open GEO12 in
/-- For a time-preserving track, let Δ be the difference between the prescribed
spatial monomorphism and the spatial derivative, extended by zero on the
time direction. The full time column of the derivative is retained. -/
theorem extendsOfSpatial (dt : ∀ x : d.X, Tangent d.X x →L[ℝ] ℝ)
    (ds : ∀ y : d.M, Tangent d.M y →L[ℝ] ℝ)
    (clock : ∀ x v, ds (d.f x) (mfderiv d.X.model d.M.model d.f x v) = dt x v)
    (Δ : ∀ x : d.X, Tangent d.X x →L[ℝ] Tangent d.M (d.f x))
    (hc : Continuous (fun z : TangentBundle d.X.model d.X =>
      (⟨d.f z.1, Δ z.1 z.2⟩ : TangentBundle d.M.model d.M)))
    (vert : ∀ x v, ds (d.f x) (Δ x v) = 0)
    (ends : ∀ x ∈ d.X.model.boundary d.X, Δ x = 0)
    (mono : ∀ x v, dt x v = 0 → mfderiv d.X.model d.M.model d.f x v + Δ x v = 0 → v = 0) :
    Extends d := by
  let A := fun x => mfderiv d.X.model d.M.model d.f x + Δ x
  refine ⟨A,?_,?_,fun x hx => by simp [A,ends x hx]⟩
  · intro x
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro v hv
    change mfderiv d.X.model d.M.model d.f x v + Δ x v = 0 at hv
    have he := congrArg (ds (d.f x)) hv
    rw [map_add,clock,vert,add_zero,map_zero] at he
    exact mono x v he hv
  · have hf := d.smooth.continuous_tangentMap (by simp)
    rw [continuous_iff_continuousAt] at hc hf ⊢
    intro z
    have h1 := hf z
    have h2 := hc z
    rw [FiberBundle.continuousAt_totalSpace] at h1 h2 ⊢
    refine ⟨h1.1,(h1.2.add h2.2).congr ?_⟩
    let e := trivializationAt (E d.M.dim) (Tangent d.M) (d.f z.1)
    have he : d.f z.1 ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
    filter_upwards [h1.1.preimage_mem_nhds (e.open_baseSet.mem_nhds he)] with y hy
    exact ((e.linear ℝ (show d.f y.1 ∈ e.baseSet from hy)).map_add
      (mfderiv d.X.model d.M.model d.f y.1 y.2) (Δ y.1 y.2)).symm

section Projection
open P202Specs.Topology P202Specs.Topology.SubgroupCover
variable {Y : Type} [TopologicalSpace Y] (π : C(d.M,Y))

/-- Project a lift by projecting a representing path. -/
def projectLift (z : Total d.b) : Total (π d.b) := mkClass ⊥ (z.2.out.map π)

theorem projectLift_mk {y : d.M} (u : PathClass d.b y) :
    projectLift d π (mkClass ⊥ u) = mkClass ⊥ (u.map π) := by
  have eq : (mkClass ⊥ u).2.out = u := JointTopology.Homotopy.HCover.class_injective
    (congrArg (Sigma.mk y) (Quotient.out_eq (mkClass ⊥ u).2))
  unfold projectLift
  rw [eq]

private theorem mapConcat {x y z : d.M} (u : PathClass x y) (v : PathClass y z) :
    (u.trans v).map π = (u.map π).trans (v.map π) := by
  induction u using Path.Homotopic.Quotient.ind with | mk u =>
    induction v using Path.Homotopic.Quotient.ind with | mk v =>
      exact congrArg Path.Homotopic.Quotient.mk (u.map_trans v π.continuous)

open P202.Topology.SubgroupCoverConstruction in
theorem continuous_projectLift : Continuous (projectLift d π) := by
  have hs : SemilocallySimplyConnected d.M := by
    intro y
    obtain ⟨U,hy,hU⟩ := DoubleTraceIntervals.sheetNeighborhood (M := d.M) y
    exact ⟨U,hU.1,hy,hU.2.2 y hy⟩
  let H := SmoothManifolds.ModelData.ModelSpace d.M.dim d.M.kind
  let : LocallyPathConnectedSpace H := by
    let := d.M.model.convex_range.locallyPathConnectedSpace
    exact d.M.model.isClosedEmbedding.isEmbedding.toHomeomorph.symm.locallyPathConnectedSpace
  let : LocallyPathConnectedSpace d.M := ChartedSpace.locallyPathConnectedSpace H d.M
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨w,b,U,hU,_,rfl⟩
  apply isOpen_iff_mem_nhds.mpr
  intro q hq
  obtain ⟨⟨z,u⟩,rfl⟩ := (JointTopology.Homotopy.HCover.identification d.b).2 q
  change projectLift d π (mkClass ⊥ u) ∈ sheet ⊥ b U at hq
  rw [projectLift_mk] at hq
  obtain ⟨V,hz,hVU,hV⟩ := neighborhoodBasis d.M hs z (π ⁻¹' U)
    (hU.1.preimage π.continuous) (sheet_endpoint_mem ⊥ b hq)
  apply mem_of_superset ((sheet_isOpen ⊥ u hV hz).mem_nhds (center_mem_sheet ⊥ u hz))
  intro r hr
  obtain ⟨η,hη,e⟩ := hr
  change projectLift d π r ∈ sheet ⊥ b U
  rw [← e,projectLift_mk,mapConcat,← sheet_recenter ⊥ b _ hq]
  exact ⟨η.map π.continuous,fun t => hVU (hη t),rfl⟩

abbrev projectedGroup : Pi1 d.M d.b →* Pi1 Y (π d.b) :=
  (⟨π,rfl⟩ : PointedMap d.M Y d.b (π d.b)).induced

theorem projectLabel {p : d.P × d.P} {g : Pi1 d.M d.b} (h : label d p g) :
    prepend (projectedGroup d π g) (projectLift d π (d.lift (d.j.incl p.2))) =
      projectLift d π (d.lift (d.j.incl p.1)) := by
  unfold label at h
  rw [← h]
  obtain ⟨⟨x,u⟩,hu⟩ := (JointTopology.Homotopy.HCover.identification d.b).2
    (d.lift (d.j.incl p.2))
  change mkClass ⊥ u = _ at hu
  have eq : pathClass (projectedGroup d π g) = (pathClass g).map π := by
    unfold projectedGroup
    rw [P202.Topology.induced_pathClass]
    exact Path.Homotopic.Quotient.cast_rfl_rfl _
  rw [← hu,JointTopology.Homotopy.HCover.prependClass,projectLift_mk,
    projectLift_mk,JointTopology.Homotopy.HCover.prependClass,eq,mapConcat]

/-- Use the spatial orientation on both slices. At the incoming end
the two source orientation changes cancel, leaving the reversal of
the target orientation. -/
def sliceWeight (incoming : d.B → Prop) (p : d.P × d.P) : ℤ :=
  chartSign d.sp p.1 * chartSign d.sp p.2 *
    (if incoming (d.g p.1) then -chartSign d.sb (d.g p.1) else chartSign d.sb (d.g p.1)) *
    sign (block d.dim (DG d p.1) (DG d p.2)).det

/-- On a movie take π to be projection off time and incoming to mark
the face at zero. This gives the equality in the spatial group ring
quotient, with each face counted in its slice orientation. -/
theorem movieEquality
    (hd : Generic d) (he : Extends d) {r a} (hr : Represents d r a)
    (incoming : d.B → Prop) :
    let w := fun p => project d.P.dim
      (MonoidAlgebra.single (projectedGroup d π (a p)) (sliceWeight d incoming p))
    (∑ p ∈ r with incoming (d.g p.1), w p) =
      ∑ p ∈ r with ¬ incoming (d.g p.1), w p := by
  intro w
  let b := fun p => project d.P.dim
    (MonoidAlgebra.single (projectedGroup d π (a p)) (weight d p))
  have h : ∑ p ∈ r, b p = 0 := by
    have h0 := congrArg (changeLabels d.P.dim (projectedGroup d π)) (((boundary d hd).2 r a hr).2 he)
    simpa only [total,map_sum,changeLabels_term,map_zero,b] using h0
  let I := fun p : d.P × d.P => incoming (d.g p.1)
  rw [← Finset.sum_filter_add_sum_filter_not r I b] at h
  have hneg : (∑ p ∈ r with I p, w p) = - ∑ p ∈ r with I p, b p := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    have hi : incoming (d.g p.1) := (Finset.mem_filter.mp hp).2
    simp only [w,b,sliceWeight,weight,ite_eq_left hi,mul_neg,neg_mul,
      MonoidAlgebra.single_neg,map_neg]
  refine hneg.trans ((neg_eq_iff_add_eq_zero.mpr h).trans ?_)
  apply Finset.sum_congr rfl
  intro p hp
  have hi : ¬ incoming (d.g p.1) := (Finset.mem_filter.mp hp).2
  simp only [w,b,sliceWeight,weight,ite_eq_right hi]
end Projection

end IndexGeometry.TOP08.DoubleTrace

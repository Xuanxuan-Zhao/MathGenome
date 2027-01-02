import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.DirichletBoundaryLimit
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.KernelComparison
import Mathlib.Geometry.Manifold.BumpFunction
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Manifold ContDiff ENNReal
namespace IndexGeometry.GEO12.DirichletKernels
open RicciFlow Geometry
local instance boundaryLimitMeasurableSpace (M : Manifold) : MeasurableSpace M := borel M
local instance boundaryLimitBorelSpace (M : Manifold) : BorelSpace M := ⟨rfl⟩
variable {M : Manifold} {D : Set M} {q : M}
set_option maxHeartbeats 800000
namespace Boundary
open KernelComparison Parabolic Sobolev
variable {g : ℝ → RiemannianMetric M} {a b : ℝ}

lemma lap_congr (m : RiemannianMetric M) {x : M} {f k : M → ℝ}
    (he : f =ᶠ[𝓝 x] k) : laplacian m f x = laplacian m k x := by
  have hg : Geometry.gradient m f =ᶠ[𝓝 x] Geometry.gradient m k := by
    filter_upwards [eventually_eventually_nhds.mpr he] with y hy
    unfold Geometry.gradient Geometry.d
    rw [EventuallyEq.mfderiv_eq hy]
    rfl
  have h (v : Tangent M x) : leviCivita m (Geometry.gradient m f) x v =
      leviCivita m (Geometry.gradient m k) x v := by
    have h' := TensorCalculus.nabla_congr m (extend x v) hg
    unfold nabla at h'
    rwa [Transport.Native.extend_self] at h'
  simp only [laplacian, divergence, traceMetric, h]

lemma extend_scalar (ho : IsOpen D) {x : M} (hx : x ∈ D) {f : M → ℝ}
    (hf : ScalarOn M D f) : ∃ k, ScalarOn M univ k ∧ f =ᶠ[𝓝 x] k := by
  obtain ⟨β,_,hβ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := M.model) x).mem_iff.mp
    (ho.mem_nhds hx)
  refine ⟨fun y => β y * f y, ?_, ?_⟩
  · intro y _
    by_cases hy : y ∈ D
    · exact (β.contMDiff.contMDiffAt.mul (hf.contMDiffAt (ho.mem_nhds hy))).contMDiffWithinAt
    apply ContMDiffAt.contMDiffWithinAt
    apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds
      (show y ∈ (tsupport β)ᶜ from fun h => hy (hβ h))] with z hz
    have hz' : β z = 0 := not_ne_iff.mp (fun h => hz (subset_tsupport _ h))
    simp [hz']
  · filter_upwards [β.eventuallyEq_one] with y hy
    simp [show β y = 1 from hy]

/-- One chart and uniform bounds for the entire strip, usable for every
smooth spatial function on D. -/
lemma local_operator (amb : M.model.boundary M = ∅) (op : IsOpen D) (hg : IsFlow g (Icc a b)) (hab : a < b)
    {o : M} (ho : o ∈ D) :
    ∃ (e : OpenPartialHomeomorph M (Coord M.dim)) (l B : ℝ),
      o ∈ e.source ∧ e.source ⊆ D ∧ 0 < l ∧ ContMDiffOn M.model 𝓘(ℝ, Coord M.dim) ∞ e e.source ∧
      ∃ (A : M × ℝ → Principal M.dim) (v : M × ℝ → Coord M.dim),
      (∀ i j, ContinuousOn (fun z => A z i j) (e.source ×ˢ Icc a b)) ∧
      ContinuousOn v (e.source ×ˢ Icc a b) ∧
      ∀ z ∈ e.source, ∀ t ∈ Icc a b, |scalar (g t) z| ≤ B ∧
      let A := A (z,t)
      let v := v (z,t)
      A.PosSemidef ∧
        (∀ w : Coord M.dim, l * ‖w‖^2 ≤ ∑ i, ∑ j, A i j * (w i * w j)) ∧
        (∑ i, A i i) ≤ B ∧ ‖v‖ ≤ B ∧
        ∀ f : M → ℝ, ScalarOn M D f →
          ContDiffAt ℝ ∞ (f ∘ e.symm) (e z) ∧
          operator A v (f ∘ e.symm) (e z) = laplacian (g t) f z := by
  have hi : M.model.IsInteriorPoint o :=
    (M.model.isInteriorPoint_iff_not_isBoundaryPoint o).mpr (by
      change o ∉ M.model.boundary M
      simp [amb])
  have ht : (chart o).target ∈ 𝓝 (chart o o) := mem_interior_iff_mem_nhds.mp
    ((ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (I := M.model) (n := ∞)
      (by simp) (chart_mem_atlas _ o) (mem_chart_source _ o)).mp hi)
  have hu : (chart o).symm ⁻¹' D ∈ 𝓝 (chart o o) :=
    ((continuousOn_extChartAt_symm o).continuousAt ht).preimage_mem_nhds
      (op.mem_nhds (by rw [(chart o).left_inv (mem_extChartAt_source o)]; exact ho))
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem ht hu)
  have hsub := hs.trans inter_subset_left
  let U := Metric.ball (chart o o) r
  have hU : IsOpen U := Metric.isOpen_ball
  have H : U ⊆ (chart o).target := Metric.ball_subset_closedBall.trans hsub
  let e := localChart o U hU H
  have hb := bounds hg hab hr hsub
  obtain ⟨B,hB⟩ := local_bounds hg hab hU H hb
  obtain ⟨l,hl,he⟩ := local_elliptic hg hsub
  refine ⟨e,l,B,⟨mem_extChartAt_source o,Metric.mem_ball_self hr⟩,?_,hl,?_,?_⟩
  · intro z hz
    have hz' : (chart o).symm (chart o z) ∈ D :=
      (hs (Metric.ball_subset_closedBall hz.2)).2
    rwa [(chart o).left_inv hz.1] at hz'
  · intro z hz
    exact (((forget M).symm.contDiff (n := ∞)).contMDiff.contMDiffAt.comp z
      (contMDiffAt_extChartAt' (I := M.model) (x := o) (by rw [← extChartAt_source M.model]; exact hz.1))).contMDiffWithinAt
  let p := fun z : M × ℝ => (chart o z.1,z.2)
  have hp : ContinuousOn p (e.source ×ˢ Icc a b) :=
    ((continuousOn_extChartAt o).comp continuousOn_fst (fun _ hz => hz.1.1)).prodMk continuousOn_snd
  have hm : MapsTo p (e.source ×ˢ Icc a b) (U ×ˢ Icc a b) := fun _ hz => ⟨hz.1.2,hz.2⟩
  refine ⟨fun z => (mat g o (p z))⁻¹,fun z => (forget M).symm (driftVec g o (p z)),?_,?_,?_⟩
  · intro i j
    obtain ⟨_,hh⟩ := (hb.inv i j).smooth.exists
    exact hh.continuousOn.comp hp hm
  · apply (forget M).symm.continuous.comp_continuousOn
    apply continuousOn_pi.mpr
    intro j
    obtain ⟨_,hh⟩ := (hb.first hU j).smooth.exists
    exact hh.continuousOn.comp hp hm
  intro z hz t hst
  have hx : chart o z ∈ U := hz.2
  have hleft := (chart o).left_inv hz.1
  obtain ⟨h₁,h₂,h₃⟩ := hB _ hx _ hst
  rw [hleft] at h₁
  refine ⟨h₁,
    (KernelInterior.chartPositive (g t) (H hx)).inv.posSemidef,he _ hx _ hst,h₂,h₃,?_⟩
  intro f hf
  have hzD : z ∈ D := hleft ▸ (show (chart o).symm (chart o z) ∈ D from
    (hs (Metric.ball_subset_closedBall hx)).2)
  obtain ⟨k,hk,hfk⟩ := extend_scalar op hzD hf
  have hcomp : f ∘ e.symm =ᶠ[𝓝 (e z)] k ∘ e.symm :=
    hfk.comp_tendsto (by
      have h := e.continuousAt_symm (e.map_source hz)
      rw [ContinuousAt,e.left_inv hz] at h
      exact h)
  have hc : ContDiffAt ℝ ∞ (k ∘ e.symm) (e z) := by
    have h := space_smooth hU H hx hk
    rw [← (forget M).apply_symm_apply (chart o z)] at h
    exact h.comp _ (forget M).contDiff.contDiffAt
  refine ⟨hc.congr_of_eventuallyEq hcomp,?_⟩
  have hEq := lap hU H hx hb hst hk
  rw [hleft] at hEq
  rw [lap_congr (g t) hfk, ← hEq]
  unfold operator
  rw [hcomp.fderiv_eq,hcomp.fderiv.fderiv_eq]
  rfl

lemma spatial_slice {I : Set ℝ} {u : ℝ → M → ℝ} (hu : SmoothOnCylinder I D u)
    {t : ℝ} (ht : t ∈ I) : ScalarOn M D (u t) :=
  hu.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ hx => ⟨ht,hx⟩)
lemma operator_sub {n : ℕ} (A : Principal n) (v : Coord n)
    {f k : Coord n → ℝ} {x : Coord n} (hf : ContDiffAt ℝ ∞ f x)
    (hk : ContDiffAt ℝ ∞ k x) :
    operator A v (f - k) x = operator A v f x - operator A v k x := by
  have he : fderiv ℝ (f - k) =ᶠ[𝓝 x] fderiv ℝ f - fderiv ℝ k := by
    filter_upwards [(hf.of_le (m := 1) (by simp)).eventually (by simp),(hk.of_le (m := 1) (by simp)).eventually (by simp)] with y hy hz
    exact fderiv_sub (hy.differentiableAt (by simp)) (hz.differentiableAt (by simp))
  unfold operator contract
  rw [he.eq_of_nhds,he.fderiv_eq, fderiv_sub
    ((hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))
    ((hk.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))]
  simp only [Pi.sub_apply,sub_apply,mul_sub,Finset.sum_sub_distrib]
  ring


open Real
structure Solution (g : ℝ → RiemannianMetric M) (a b : ℝ) (D : Set M)
    (u : ℝ → M → ℝ) : Prop where
  bd : ZeroBoundary (Icc a b) D u
  sm : SmoothOnCylinder (Ico a b) D u
  rate : ∀ t ∈ Ico a b, ∀ x ∈ D, HasDerivWithinAt (fun r => u r x)
    (-laplacian (g t) (u t) x + scalar (g t) x * u t x) (Ico a b) t

/-- Reverse time and apply matrix comparison only at a putative strict violation.
The compact comparison set can have artificial faces inside the domain. -/
lemma compare (d : Domain D q) (hg : IsFlow g (Icc a b)) (hab : a < b)
    {u : ℝ → M → ℝ} (hu : Solution g a b D u)
    {K : Set M} (hc : IsCompact K) (hs : K ⊆ closure D)
    {w : ℝ → M → ℝ} (hw : ContinuousOn (Function.uncurry w) (Icc a b ×ˢ K))
    (hi : ∀ x ∈ K, u b x ≤ w b x)
    (C : ℝ)
    (h : ∀ t ∈ Ico a b, ∀ x ∈ K, w t x < u t x →
      x ∈ D ∧ K ∈ 𝓝 x ∧ -scalar (g t) x ≤ C ∧
      (∃ U ∈ 𝓝 x, ScalarOn M U (w t)) ∧
      ∃ r, HasDerivWithinAt (fun s => w s x) r (Ico a b) t ∧
        laplacian (g t) (w t) x - scalar (g t) x * w t x ≤ -r) :
    ∀ t ∈ Icc a b, ∀ x ∈ K, u t x ≤ w t x := by
  let F := fun s x => w (-s) x - u (-s) x
  have hrev : MapsTo (fun y => -y) (Ioc (-b) (-a)) (Ico a b) := by
    intro y hy
    exact ⟨by linarith [hy.2],by linarith [hy.1]⟩
  have H : ∀ s ∈ Icc (-b) (-a), ∀ x ∈ K, 0 ≤ F s x := by
    apply matrixComparison K (-b) (-a) C (fun s x => -scalar (g (-s)) x) F hc
    · exact (hw.sub (hu.bd.1.mono (prod_mono_right hs))).comp
        (f := fun z : ℝ × M => (-z.1,z.2))
        (continuous_fst.neg.prodMk continuous_snd).continuousOn
        (fun z hz => ⟨rev_mem (Subset.refl _) hz.1,hz.2⟩)
    · intro x hx
      simpa [F] using sub_nonneg.mpr (hi x hx)
    intro s hst x hx hn
    have ht := hrev hst
    obtain ⟨hxD,hK,hC,⟨U,hU,hsm⟩,r,hr,hl⟩ := h _ ht x hx (sub_neg.mp hn)
    let V := D ∩ interior U
    have hv : x ∈ V := ⟨hxD,mem_interior_iff_mem_nhds.mpr hU⟩
    obtain ⟨e,_,_,he,_,_,_,A,v,_,_,hop⟩ := local_operator d.ambient
      (d.opened.inter isOpen_interior) hg hab hv
    obtain ⟨_,hA,_,_,_,hf⟩ := hop x he _ (Ico_subset_Icc_self ht)
    obtain ⟨hw',ew⟩ := hf _ (hsm.mono (inter_subset_right.trans interior_subset))
    obtain ⟨hu',eu⟩ := hf _ ((spatial_slice hu.sm ht).mono inter_subset_left)
    have hd := (hr.sub (hu.rate _ ht x hxD)).comp s
      (hasDerivAt_id' s).neg.hasDerivWithinAt hrev
    refine ⟨hK,hC,M.dim,e,A (x,-s),v (x,-s),he,hA,(hw'.sub hu').of_le (by simp),_,
      hd.mono_of_mem_nhdsWithin (Ioc_mem_nhdsLT_of_mem hst),?_⟩
    have heq := operator_sub (A (x,-s)) (v (x,-s)) hw' hu'
    rw [ew,eu] at heq
    change operator (A (x,-s)) (v (x,-s)) ((w (-s) ∘ e.symm) - (u (-s) ∘ e.symm)) (e x) + _ ≤ _
    rw [heq]
    unfold F
    linarith
  intro t ht x hx
  simpa [F] using H (-t) ⟨neg_le_neg ht.2,neg_le_neg ht.1⟩ x hx

lemma scalarBound (d : Domain D q) (hg : IsFlow g (Icc a b)) (hab : a < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, ∀ x ∈ closure D, -scalar (g t) x ≤ C := by
  have aux (x : M) : ∃ U ∈ 𝓝 x, ∃ B : ℝ, ∀ y ∈ U, ∀ t ∈ Icc a b,
      -scalar (g t) y ≤ B := by
    obtain ⟨e,_,B,hx,_,_,_,_,_,_,_,he⟩ := local_operator d.ambient isOpen_univ hg hab (mem_univ x)
    exact ⟨e.source,e.open_source.mem_nhds hx,B,fun y hy t ht =>
      (neg_le_abs _).trans (he y hy t ht).1⟩
  choose U hU B hB using aux
  obtain ⟨s,hs⟩ := d.compact.elim_nhds_subcover U (fun x _ => hU x)
  obtain ⟨C,hC⟩ := (s.finite_toSet.image B).bddAbove
  refine ⟨max C 0,le_max_right _ _,fun t ht x hx => ?_⟩
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hs.2 hx)
  exact (hB y x hxy _ ht).trans ((hC ⟨y,hy,rfl⟩).trans (le_max_left _ _))

lemma lapConst (d : Domain D q) (hg : IsFlow g (Icc a b)) (hab : a < b)
    {t : ℝ} (ht : t ∈ Icc a b) (x : M) (c : ℝ) :
    laplacian (g t) (fun _ => c) x = 0 := by
  obtain ⟨e,_,_,he,_,_,_,A,v,_,_,hop⟩ := local_operator d.ambient isOpen_univ hg hab (mem_univ x)
  obtain ⟨_,_,_,_,_,hf⟩ := hop x he _ ht
  rw [← (hf _ (contMDiffOn_const (c := c))).2]
  simp [operator,contract,Function.comp_def]

variable {u : ℕ → ℝ → M → ℝ}
def InteriorBound (a b : ℝ) (D : Set M) (q : M) (u : ℕ → ℝ → M → ℝ) :=
  ∀ K : Set M, IsCompact K → K ⊆ D → q ∉ K →
    ∃ B : ℝ, ∀ᶠ n in atTop, ∀ t ∈ Ico a b, ∀ x ∈ K, u n t x ≤ B

/-- The frontier of a neighborhood of the pole is compactly contained in D.
An exponential supersolution propagates its bound throughout the complement. -/
lemma outside (d : Domain D q) (hg : IsFlow g (Icc a b)) (hab : a < b)
    (hu : ∀ n, Solution g a b D (u n)) (hb : InteriorBound a b D q u)
    (hi : ∀ U ∈ 𝓝 q, ∀ᶠ n in atTop, ∀ x ∈ D, x ∉ U → u n b x = 0) :
    ∃ W : Set M, IsOpen W ∧ frontier D ⊆ W ∧ ∃ B : ℝ, 0 < B ∧
      ∀ᶠ n in atTop, ∀ t ∈ Ico a b, ∀ x ∈ W ∩ closure D, u n t x ≤ B := by
  obtain ⟨β,_,hs⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := M.model) q).mem_iff.mp (d.opened.mem_nhds d.pole)
  let U := interior (tsupport β)
  have ho : IsOpen U := isOpen_interior
  have hD : closure U ⊆ D := (closure_minimal interior_subset (isClosed_tsupport _)).trans hs
  have hq : {q} ⊆ U := singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr (by
    filter_upwards [β.eventuallyEq_one] with y hy
    exact subset_tsupport _ (show β y ≠ 0 by rw [show β y = 1 from hy]; norm_num)))
  have hqu : q ∈ U := hq (mem_singleton q)
  obtain ⟨L,hL⟩ := hb (frontier U)
    (d.compact.of_isClosed_subset isClosed_frontier
      (frontier_subset_closure.trans (hD.trans subset_closure)))
    (frontier_subset_closure.trans hD) (fun h => h.2 (ho.interior_eq.symm ▸ hqu))
  obtain ⟨C,hC,hsc⟩ := scalarBound d hg hab
  let K := closure D \ U
  let w := fun t : ℝ => exp (C * (b-t)) * max L 1
  have hp : 0 < max L 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hw (t) : 0 < w t := mul_pos (exp_pos _) hp
  refine ⟨(closure U)ᶜ,isClosed_closure.isOpen_compl,fun x hx h =>
    hx.2 (d.opened.interior_eq.symm ▸ hD h),w a,hw _,?_⟩
  filter_upwards [hL,hi U (ho.mem_nhds hqu)] with n hn h0
  have cmp : ∀ t ∈ Icc a b, ∀ x ∈ K, u n t x ≤ w t := by
    apply compare d hg hab (hu n) (d.compact.diff ho) sdiff_subset
      (w := fun t _ => w t) (by unfold Function.uncurry w; fun_prop) _ C
    · intro t ht x hx h
      have ht' := Ico_subset_Icc_self ht
      have hxD : x ∈ D := by
        by_contra he
        rw [(hu n).bd.2 t ht' x ⟨hx.1,fun hz => he (interior_subset hz)⟩] at h
        exact (hw t).not_gt h
      have hxU : x ∉ closure U := by
        intro he
        have h1 : 1 ≤ exp (C * (b-t)) := one_le_exp_iff.mpr
          (mul_nonneg hC (sub_nonneg.mpr ht.2.le))
        exact h.not_ge ((hn t ht x ⟨he,fun hz => hx.2 (interior_subset hz)⟩).trans
          ((le_max_left L 1).trans (le_mul_of_one_le_left hp.le h1)))
      refine ⟨hxD,inter_mem (mem_of_superset (d.opened.mem_nhds hxD) subset_closure)
        (mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds hxU)
          (compl_subset_compl.mpr subset_closure)),hsc _ ht' _ hx.1,
        ⟨univ,univ_mem,contMDiffOn_const⟩,exp (C * (b-t)) * (C * -1) * max L 1,?_,?_⟩
      · exact ((((hasDerivAt_id' t).const_sub b).const_mul C).exp.mul_const
          (max L 1)).hasDerivWithinAt
      rw [lapConst d hg hab ht']
      have hle := mul_le_mul_of_nonneg_right (hsc _ ht' _ hx.1) (hw t).le
      unfold w at *
      linarith
    · intro x hx
      by_cases h : x ∈ D
      · rw [h0 x h hx.2]
        exact (hw b).le
      rw [(hu n).bd.2 b (right_mem_Icc.mpr hab.le) x ⟨hx.1,fun hz => h (interior_subset hz)⟩]
      exact (hw b).le
  intro t ht x hx
  exact (cmp t (Ico_subset_Icc_self ht) x ⟨hx.2,fun h => hx.1 (subset_closure h)⟩).trans
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (sub_le_sub_left ht.1 _) hC)) hp.le)

lemma extension {I : Set ℝ} (ho : IsOpen D) {v : ℝ → M → ℝ}
    (hv : SmoothOnCylinder I D v)
    (hn : ∀ t ∈ I, ∀ x ∈ D, 0 ≤ v t x)
    (hb : ∀ x ∈ frontier D, ∃ F : M → ℝ, ContinuousAt F x ∧ F x = 0 ∧
      ∀ᶠ y in 𝓝 x, y ∈ D → ∀ t ∈ I, v t y ≤ F y) :
    ∃ w, (∀ t ∈ I, EqOn (w t) (v t) D) ∧ ZeroBoundary I D w := by
  classical
  let w := fun t x => if x ∈ D then v t x else 0
  refine ⟨w,fun t _ x hx => ite_eq_left hx,?_,fun t _ x hx =>
    ite_eq_right (show x ∉ D from fun h => hx.2 (ho.interior_eq.symm ▸ h))⟩
  rintro ⟨t,x⟩ ⟨ht,hx⟩
  by_cases h : x ∈ D
  · have hd : I ×ˢ D ∈ 𝓝[I ×ˢ closure D] (t,x) := by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (continuous_snd.continuousAt.preimage_mem_nhds (ho.mem_nhds h))] with z hz hz'
      exact ⟨hz.1,hz'⟩
    exact ((hv.continuousOn (t,x) ⟨ht,h⟩).mono_of_mem_nhdsWithin hd).congr_of_eventuallyEq
      (Filter.Eventually.mono (eventually_mem_set.mpr hd) fun z hz => ite_eq_left hz.2) (ite_eq_left h)
  obtain ⟨F,hF,h0,he⟩ := hb x ⟨hx,fun hz => h (interior_subset hz)⟩
  change Tendsto _ _ (𝓝 (w t x))
  rw [show w t x = 0 from ite_eq_right h]
  have htend : Tendsto (fun z : ℝ × M => |F z.2|) (𝓝[I ×ˢ closure D] (t,x)) (𝓝 0) := by
    simpa [h0,Function.comp_def] using (hF.abs.comp (continuous_snd.continuousAt (x := (t,x)))).continuousWithinAt
      (s := I ×ˢ closure D) |>.tendsto
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend
  · filter_upwards [self_mem_nhdsWithin] with z hz
    change 0 ≤ w z.1 z.2
    unfold w
    split_ifs with H
    · exact hn _ hz.1 _ H
    exact le_rfl
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (continuous_snd.continuousAt.preimage_mem_nhds he)] with z hz hz'
  change w z.1 z.2 ≤ |F z.2|
  unfold w
  split_ifs with h'
  · exact (hz' h' _ hz.1).trans (le_abs_self _)
  exact abs_nonneg _


variable {n : ℕ}
def components (F : Coord n → ℝ) (z : Coord n) : Coord n :=
  WithLp.toLp 2 fun i => fderiv ℝ F z (EuclideanSpace.single i 1)

lemma components_ne {f : M → ℝ} {e : OpenPartialHomeomorph M (Coord n)} {x : M}
    (hx : x ∈ e.source) (he : MDifferentiableAt M.model 𝓘(ℝ, Coord n) e x)
    (hf : ContDiffAt ℝ ∞ (f ∘ e.symm) (e x))
    (hd : mfderiv M.model 𝓘(ℝ, ℝ) f x ≠ 0) :
    components (f ∘ e.symm) (e x) ≠ 0 := by
  intro h
  have hz : fderiv ℝ (f ∘ e.symm) (e x) = 0 := by
    ext v
    rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v, map_sum]
    apply Finset.sum_eq_zero
    intro i _
    have hi := congrArg (fun z : Coord n => z i) h
    rw [map_smul, EuclideanSpace.basisFun_apply]
    change fderiv ℝ (f ∘ e.symm) (e x) (EuclideanSpace.single i 1) = 0 at hi
    rw [hi, smul_zero]
  have hEq : f =ᶠ[𝓝 x] (f ∘ e.symm) ∘ e := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    simp [e.left_inv hy]
  apply hd
  rw [hEq.mfderiv_eq,mfderiv_comp x (hf.contMDiffAt.mdifferentiableAt (by simp)) he,
    mfderiv_eq_fderiv,hz]
  simp

lemma opScale (A : Principal n) (v : Coord n) {f : Coord n → ℝ}
    {z : Coord n} (hf : ContDiffAt ℝ ∞ f z) (c : ℝ) :
    operator A v (fun y => c * f y) z = c * operator A v f z := by
  have he : fderiv ℝ (fun y => c * f y) =ᶠ[𝓝 z] c • fderiv ℝ f := by
    filter_upwards [(hf.of_le (m := 1) (by simp)).eventually (by simp)] with y hy
    exact fderiv_const_smul (hy.differentiableAt (by simp)) c
  unfold operator contract
  rw [he.eq_of_nhds,he.fderiv_eq,fderiv_const_smul
    ((hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))]
  simp only [Pi.smul_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,mul_add,Finset.mul_sum]
  simp only [mul_left_comm c]

lemma opContinuous {e : OpenPartialHomeomorph M (Coord n)} {A : M × ℝ → Principal n}
    {v : M × ℝ → Coord n} {x : M} {t : ℝ} {S : Set (M × ℝ)}
    (ha : ∀ i j, ContinuousWithinAt (fun z => A z i j) S (x,t))
    (hv : ContinuousWithinAt v S (x,t)) (hx : x ∈ e.source)
    {F : Coord n → ℝ} (hf : ContDiffAt ℝ ∞ F (e x)) :
    ContinuousWithinAt (fun z => operator (A z) (v z) F (e z.1)) S (x,t) := by
  have he : ContinuousAt (fun z : M × ℝ => e z.1) (x,t) :=
    (e.continuousAt hx).comp continuous_fst.continuousAt
  have hd := hf.fderiv_right (m := ∞) (by simp)
  have h₁ := (hd.continuousAt.comp (f := fun z : M × ℝ => e z.1) he).continuousWithinAt (s := S)
  have h₂ := (((hd.fderiv_right (m := ∞) (by simp)).continuousAt).comp (f := fun z : M × ℝ => e z.1) he).continuousWithinAt (s := S)
  unfold operator contract
  refine (h₁.clm_apply hv).add ?_
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro j _
  exact (ha i j).mul ((h₂.clm_apply continuousWithinAt_const).clm_apply continuousWithinAt_const)

lemma opSquare (A : Principal n) (v : Coord n) {φ : Coord n → ℝ} {z : Coord n}
    (hφ : ContDiffAt ℝ ∞ φ z) (hz : φ z = 0) :
    operator A v (fun y => φ y ^ 2) z =
      2 * ∑ i, ∑ j, A i j * (components φ z i * components φ z j) := by
  let η := fun x : ℝ => x ^ 2
  have hη : ContDiff ℝ ∞ η := by unfold η; fun_prop
  let L := fderiv ℝ φ
  let w : Coord n := WithLp.toLp 2 (fun i => L z (EuclideanSpace.single i 1))
  have hd := hη.differentiable (by simp)
  have hdd := (contDiff_infty_iff_deriv.mp hη).2.differentiable (by simp)
  have he : fderiv ℝ (η ∘ φ) =ᶠ[𝓝 z] fun y => deriv η (φ y) • L y := by
    filter_upwards [(hφ.of_le (m := 1) (by simp)).eventually (by simp)] with y hy
    exact ((hd (φ y)).hasDerivAt.comp_hasFDerivAt y
      (hy.differentiableAt (by simp)).hasFDerivAt).fderiv
  have hD := (hdd (φ z)).hasDerivAt.comp_hasFDerivAt z
    (hφ.differentiableAt (by simp)).hasFDerivAt
  have hL : DifferentiableAt ℝ L z :=
    (hφ.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have he' : operator A v (η ∘ φ) z = deriv η (φ z) * operator A v φ z +
      deriv (deriv η) (φ z) * (∑ i, ∑ j, A i j * (w i * w j)) := by
    unfold operator contract
    have hD2 := fderiv_fun_smul hD.differentiableAt hL
    rw [hD.fderiv] at hD2
    simp only [Function.comp_def] at hD2
    rw [he.fderiv_eq, he.eq_of_nhds,hD2]
    simp only [add_apply,ContinuousLinearMap.smulRight_apply,
      smul_apply,smul_eq_mul, mul_add,Finset.mul_sum]
    rw [add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp only [w,L]
    ring

  have de : deriv η = fun x => 2 * x := by
    ext x
    simp [η,deriv_pow]
  rw [de,hz] at he'
  have h2 : deriv (fun x : ℝ => 2*x) 0 = 2 := by simp
  simp only [h2, mul_zero, zero_mul, zero_add] at he'
  exact he'

lemma lapCont (amb : M.model.boundary M = ∅) (op : IsOpen D)
    (hg : IsFlow g (Icc a b)) (hab : a < b)
    {x : M} (hx : x ∈ D) {f : M → ℝ} (hf : ScalarOn M D f) {t : ℝ} (ht : t ∈ Icc a b) :
    ContinuousWithinAt (fun z : M × ℝ => laplacian (g z.2) f z.1)
      (univ ×ˢ Icc a b) (x,t) := by
  obtain ⟨e,_,_,he,_,_,_,A,v,ha,hv,hop⟩ := local_operator amb op hg hab hx
  have hs : e.source ×ˢ Icc a b ∈ 𝓝[univ ×ˢ Icc a b] (x,t) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (continuous_fst.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds he))] with z hz hz'
    exact ⟨hz',hz.2⟩
  have hd := ((hop x he t ht).2.2.2.2.2 f hf).1
  have h := opContinuous (fun i j => ha i j (x,t) ⟨he,ht⟩) (hv (x,t) ⟨he,ht⟩) he hd
  apply (h.mono_of_mem_nhdsWithin hs).congr_of_eventuallyEq
  · filter_upwards [hs] with z hz
    exact ((hop _ hz.1 _ hz.2).2.2.2.2.2 f hf).2.symm
  exact ((hop x he t ht).2.2.2.2.2 f hf).2.symm

lemma lapScale (amb : M.model.boundary M = ∅) (op : IsOpen D)
    (hg : IsFlow g (Icc a b)) (hab : a < b)
    {x : M} (hx : x ∈ D) {f : M → ℝ} (hf : ScalarOn M D f) {t : ℝ} (ht : t ∈ Icc a b)
    (c : ℝ) : laplacian (g t) (fun y => c * f y) x = c * laplacian (g t) f x := by
  obtain ⟨e,_,_,he,_,_,_,A,v,_,_,hop⟩ := local_operator amb op hg hab hx
  have H := (hop x he t ht).2.2.2.2.2
  rw [← (H f hf).2,← (H (fun y => c * f y) (contMDiffOn_const.mul hf)).2]
  exact opScale _ _ (H f hf).1 c

lemma negativeJet (d : Domain D q) (hg : IsFlow g (Icc a b)) (hab : a < b)
    {x : M} {U : Set M} (ho : IsOpen U) (hx : x ∈ U)
    {f h : M → ℝ} (hf : ScalarOn M U f) (hh : ScalarOn M U h)
    (h0 : f x = 0) (hd : mfderiv M.model 𝓘(ℝ, ℝ) f x ≠ 0) :
    ∃ k : ℝ, 0 < k ∧ ∀ t ∈ Icc a b,
      laplacian (g t) (fun y => h y - k * f y ^ 2) x < 0 := by
  have hc : ContinuousOn (fun t => laplacian (g t) h x) (Icc a b) := by
    intro t ht
    exact (lapCont d.ambient ho hg hab hx hh ht).comp
      (f := fun r => (x,r)) (continuousWithinAt_const.prodMk continuousWithinAt_id)
      (fun r hr => ⟨trivial,hr⟩)
  obtain ⟨L,hL⟩ := isCompact_Icc.bddAbove_image hc
  obtain ⟨e,l,_,he,_,hl,hs,A,v,_,_,hop⟩ := local_operator d.ambient ho hg hab hx
  have hf' := ((hop x he a (left_mem_Icc.mpr hab.le)).2.2.2.2.2 f hf).1
  let w := components (f ∘ e.symm) (e x)
  have hw : w ≠ 0 := components_ne he
    ((hs.contMDiffAt (e.open_source.mem_nhds he)).mdifferentiableAt (by simp)) hf' hd
  have hp : 0 < 2 * (l * ‖w‖ ^ 2) := by positivity
  let k := (|L|+1) / (2 * (l * ‖w‖ ^ 2))
  have hk : 0 < k := by unfold k; positivity
  refine ⟨k,hk,fun t ht => ?_⟩
  obtain ⟨_,_,ha,_,_,H⟩ := hop x he t ht
  have hm : ScalarOn M U (fun y => k * f y ^ 2) :=
    contMDiffOn_const.mul (hf.pow 2)
  have hop' := operator_sub (A (x,t)) (v (x,t)) (H h hh).1 (H _ hm).1
  rw [← (H (fun y => h y - k * f y ^ 2) (hh.sub hm)).2]
  refine lt_of_eq_of_lt hop' ?_
  change operator (A (x,t)) (v (x,t)) (h ∘ e.symm) (e x) - operator (A (x,t)) (v (x,t)) (fun y => k * (f ∘ e.symm) y ^ 2) (e x) < 0
  rw [(H _ hh).2, opScale _ _ (hf'.pow 2) k, opSquare _ _ hf' (by simp [h0,e.left_inv he])]
  have hk' : k * (2 * (l * ‖w‖ ^ 2)) = |L| + 1 := div_mul_cancel₀ _ hp.ne'
  have hle : laplacian (g t) h x ≤ L := hL ⟨t,ht,rfl⟩
  exact sub_neg.mpr ((hle.trans_lt ((le_abs_self L).trans_lt (lt_add_one _))).trans_le
    (hk'.symm.le.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (ha w) (by norm_num)) hk.le)))

/-- Use the defining function f corrected by squared chart distance and −k f².
Ellipticity makes the Laplacian strictly negative at x for large k uniformly in time.
The distance term gives strict positivity away from x on the closed domain locally. -/
lemma barrier (d : Domain D q) (hg : IsFlow g (Icc a b)) (hab : a < b)
    {x : M} (hx : x ∈ frontier D) (C : ℝ) :
    ∃ (U : Set M) (F : M → ℝ), IsOpen U ∧ x ∈ U ∧ ScalarOn M U F ∧ F x = 0 ∧
      (∀ y ∈ U ∩ closure D, y ≠ x → 0 < F y) ∧
      ∀ y ∈ U, ∀ t ∈ Icc a b, laplacian (g t) F y + C * F y < 0 := by
  obtain ⟨V,ho,hxV,f,hf,h0,hd,hD⟩ := d.regular x hx
  obtain ⟨e,_,_,he,hs,_,he',_⟩ := local_operator d.ambient ho hg hab hxV
  let h := fun y => f y + ‖e y - e x‖ ^ 2
  have hh : ScalarOn M e.source h := by
    have hn : ContDiff ℝ ∞ (fun z : Coord M.dim => ‖z‖ ^ 2) := contDiff_norm_sq ℝ
    exact (hf.mono hs).add (hn.contMDiff.comp_contMDiffOn (he'.sub contMDiffOn_const))
  obtain ⟨k,hk,hk'⟩ := negativeJet d hg hab e.open_source he (hf.mono hs) hh h0 hd
  let F := fun y => h y - k * f y ^ 2
  have hF : ScalarOn M e.source F := hh.sub (contMDiffOn_const.mul ((hf.mono hs).pow 2))
  have hz : F x = 0 := by simp [F,h,h0]
  have ha : ∀ᶠ y in 𝓝 x, ∀ t ∈ Icc a b, laplacian (g t) F y + C * F y < 0 := by
    refine Filter.Eventually.mono ((isCompact_Icc (a := a) (b := b)).eventually_forall_of_forall_eventually (P := fun y t => t ∈ Icc a b → laplacian (g t) F y + C * F y < 0) ?_) (fun y hy t ht => hy t ht ht)
    intro t ht
    have hc : ContinuousWithinAt (fun z : M × ℝ => laplacian (g z.2) F z.1 + C * F z.1)
        (univ ×ˢ Icc a b) (x,t) :=
      (lapCont d.ambient e.open_source hg hab he hF ht).add
        (continuousWithinAt_const.mul
          (((hF.continuousOn.continuousAt (e.open_source.mem_nhds he)).comp (x := (x,t)) (f := Prod.fst)
            continuous_fst.continuousAt).continuousWithinAt))
    have hlt := hc.eventually (gt_mem_nhds (show laplacian (g t) F x + C * F x < 0 by
      rw [hz,mul_zero,add_zero]; exact hk' t ht))
    rw [eventually_nhdsWithin_iff] at hlt
    exact hlt.mono fun z h ht' => h ⟨trivial,ht'⟩
  have hb : ∀ᶠ y in 𝓝 x, k * f y < 1 :=
    (continuousAt_const.mul (hf.continuousOn.continuousAt (ho.mem_nhds hxV))).eventually
      (gt_mem_nhds (by simp [h0]))
  obtain ⟨U,hU,hu,hxU⟩ := mem_nhds_iff.mp (inter_mem (e.open_source.mem_nhds he) (ha.and hb))
  refine ⟨U,F,hu,hxU,hF.mono (fun y hy => (hU hy).1),hz,?_,fun y hy => (hU hy).2.1⟩
  rintro y ⟨hy,hyD⟩ hne
  have hy' := hs (hU hy).1
  have hf0 : 0 ≤ f y := by
    by_contra! hneg
    obtain ⟨z,hz',hzD⟩ := mem_closure_iff_nhds.mp hyD _
      (inter_mem (ho.mem_nhds hy') ((hf.continuousOn.continuousAt
        (ho.mem_nhds hy')).preimage_mem_nhds (gt_mem_nhds hneg)))
    exact (show f z < 0 from hz'.2).not_ge ((hD z hz'.1).mp hzD).le
  have hp : 0 < ‖e y - e x‖ ^ 2 := by
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr
      (fun heq => hne (e.injOn (hU hy).1 he heq))))
  have hl := mul_nonneg hf0 (sub_nonneg.mpr (hU hy).2.2.le)
  unfold F h
  nlinarith

/-- Scale the barrier to dominate the common exterior bound on the artificial face. -/
lemma localEstimate (d : Domain D q) (hg : IsFlow g (Icc a b)) (hab : a < b)
    (hu : ∀ n, Solution g a b D (u n)) (hb : InteriorBound a b D q u)
    (hi : ∀ U ∈ 𝓝 q, ∀ᶠ n in atTop, ∀ x ∈ D, x ∉ U → u n b x = 0)
    {x : M} (hx : x ∈ frontier D) :
    ∃ G : M → ℝ, ContinuousAt G x ∧ G x = 0 ∧
      ∀ᶠ y in 𝓝 x, y ∈ D → ∀ t ∈ Ico a b, ∀ᶠ n in atTop, u n t y ≤ G y := by
  obtain ⟨C,_,hC⟩ := scalarBound d hg hab
  obtain ⟨U,F,ho,hxU,hF,h0,hpos,hl⟩ := barrier d hg hab hx C
  obtain ⟨W,hw,hxW,B,hB,hb'⟩ := outside d hg hab hu hb hi
  have hxq : x ≠ q := fun h => hx.2 (d.opened.interior_eq.symm ▸ h.symm ▸ d.pole)
  obtain ⟨β,_,hs⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := M.model) x).mem_iff.mp
    (inter_mem (inter_mem (ho.mem_nhds hxU) (hw.mem_nhds (hxW hx)))
      (isClosed_singleton.isOpen_compl.mem_nhds (show x ∈ ({q} : Set M)ᶜ from hxq)))
  let S := tsupport β
  let K := S ∩ closure D
  have hxS : S ∈ 𝓝 x := by
    filter_upwards [β.eventuallyEq_one] with y hy
    exact subset_tsupport _ (show β y ≠ 0 by rw [show β y = 1 from hy]; norm_num)
  have hqS : Sᶜ ∈ 𝓝 q := (isClosed_tsupport β).isOpen_compl.mem_nhds
    (fun h => (hs h).2 rfl)
  have hc : IsCompact K := d.compact.inter_left (isClosed_tsupport _)
  have hKU : K ⊆ U := fun _ hy => (hs hy.1).1.1
  have hnn (y) (hy : y ∈ K) : 0 ≤ F y := by
    by_cases h : y = x
    · simp [h,h0]
    exact (hpos y ⟨hKU hy,hy.2⟩ h).le
  have hr : ∃ r : ℝ, 0 < r ∧ ∀ y ∈ K \ interior S, r ≤ F y := by
    by_cases H : (K \ interior S).Nonempty
    · obtain ⟨z,hz,hmin⟩ := (hc.diff isOpen_interior).exists_isMinOn H
        (hF.continuousOn.mono (sdiff_subset.trans hKU))
      exact ⟨F z,hpos z ⟨hKU hz.1,hz.1.2⟩ (fun h => hz.2 (h.symm ▸
        mem_interior_iff_mem_nhds.mpr hxS)),fun _ hy => hmin hy⟩
    exact ⟨1,one_pos,fun y hy => (H ⟨y,hy⟩).elim⟩
  obtain ⟨r,hr,hr'⟩ := hr
  let c := B / r
  have hp : 0 < c := div_pos hB hr
  let G := fun y => c * F y
  have hG : ScalarOn M U G := contMDiffOn_const.mul hF
  have hn (y) (hy : y ∈ K) : 0 ≤ G y := mul_nonneg hp.le (hnn y hy)
  refine ⟨G,hG.continuousOn.continuousAt (ho.mem_nhds hxU),by simp [G,h0],?_⟩
  filter_upwards [hxS] with y hy
  intro hyD t ht
  filter_upwards [hb',hi _ hqS] with n hB' hi'
  refine compare d hg hab (hu n) hc inter_subset_right (w := fun _ => G)
    ((hG.continuousOn.mono hKU).comp continuousOn_snd (fun _ hz => hz.2)) ?_ C ?_ t
    (Ico_subset_Icc_self ht) y ⟨hy,subset_closure hyD⟩
  · intro z hz
    by_cases h : z ∈ D
    · rw [hi' z h (fun h' => h' hz.1)]
      exact hn z hz
    rw [(hu n).bd.2 _ (right_mem_Icc.mpr hab.le) z ⟨hz.2,fun he => h (interior_subset he)⟩]
    exact hn z hz
  intro s hst z hz hlt
  have ht' := Ico_subset_Icc_self hst
  have hzD : z ∈ D := by
    by_contra h
    rw [(hu n).bd.2 _ ht' z ⟨hz.2,fun he => h (interior_subset he)⟩] at hlt
    exact hlt.not_ge (hn z hz)
  have hzS : z ∈ interior S := by
    by_contra he
    have hle := hB' s hst z ⟨(hs hz.1).1.2,hz.2⟩
    exact hlt.not_ge (hle.trans ((div_mul_cancel₀ B hr.ne').symm.le.trans
      (mul_le_mul_of_nonneg_left (hr' z ⟨hz,he⟩) hp.le)))
  have hsc := hC s ht' z hz.2
  refine ⟨hzD,inter_mem (mem_interior_iff_mem_nhds.mp hzS)
    (mem_of_superset (d.opened.mem_nhds hzD) subset_closure),hsc,
    ⟨U,ho.mem_nhds (hKU hz),hG⟩,0,(hasDerivAt_const _ _).hasDerivWithinAt,?_⟩
  have h₁ := mul_le_mul_of_nonneg_right hsc (hn z hz)
  have h₂ := mul_neg_of_pos_of_neg hp (hl z (hKU hz) s ht')
  unfold G at *
  rw [lapScale d.ambient ho hg hab (hKU hz) hF ht']
  linarith

theorem limit_of_interiorBound (d : Domain D q) (hg : IsFlow g (Icc a b)) (hab : a < b)
    (hu : ∀ n, Solution g a b D (u n)) (hb : InteriorBound a b D q u)
    (hn : ∀ n t, t ∈ Ico a b → ∀ x ∈ D, 0 ≤ u n t x)
    {f : ℕ → M → ℝ} (he : ∀ n, EqOn (u n b) (f n) D)
    (hs : ∀ U ∈ 𝓝 q, ∀ᶠ n in atTop, tsupport (f n) ⊆ U)
    {v : ℝ → M → ℝ} (hv : ∀ t ∈ Ico a b, ∀ x ∈ D,
      Tendsto (fun n => u n t x) atTop (𝓝 (v t x)))
    (hsm : SmoothOnCylinder (Ico a b) D v) :
    ∃ w, (∀ t ∈ Ico a b, EqOn (w t) (v t) D) ∧ ZeroBoundary (Ico a b) D w := by
  have hi : ∀ U ∈ 𝓝 q, ∀ᶠ n in atTop, ∀ x ∈ D, x ∉ U → u n b x = 0 := by
    intro U hU
    filter_upwards [hs U hU] with n h
    intro x hx hne
    rw [he n hx]
    exact not_ne_iff.mp fun h' => hne (h (subset_tsupport _ h'))
  apply extension d.opened hsm (fun t ht x hx =>
    ge_of_tendsto (hv t ht x hx) (Eventually.of_forall fun n => hn n t ht x hx))
  intro x hx
  obtain ⟨G,hG,h0,hb'⟩ := localEstimate d hg hab hu hb hi hx
  exact ⟨G,hG,h0,hb'.mono fun y hy hyD t ht =>
    le_of_tendsto (hv t ht y hyD) (hy hyD t ht)⟩
lemma smooth_positive_part {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ → ℝ, ContDiff ℝ ∞ η ∧ Monotone (deriv η) ∧ (∀ x, 0 ≤ deriv η x) ∧
      (∀ x ≤ ε, η x = 0) ∧ (∀ x, 0 ≤ η x) ∧
      (∀ x, 0 ≤ x → η x ≤ x) ∧ ∀ x, x - 2*ε ≤ η x := by
  let p (x : ℝ) := Real.smoothTransition ((x-ε)/ε)
  let η (x : ℝ) := ∫ y in ε..x, p y
  have hp : ContDiff ℝ ∞ p := Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const ε)
  have hd (x) : HasDerivAt η (p x) x :=
    intervalIntegral.integral_hasDerivAt_right (hp.continuous.intervalIntegrable _ _)
      (hp.continuous.stronglyMeasurableAtFilter _ _) hp.continuous.continuousAt
  have he : deriv η = p := funext fun x => (hd x).deriv
  have hz (x) (hx : x ≤ ε) : η x = 0 := by
    trans ∫ _y in ε..x, (0 : ℝ)
    · apply intervalIntegral.integral_congr
      rw [uIcc_of_ge hx]
      exact fun y hy => Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy.2) hε.le)
    simp
  have hn (x) : 0 ≤ η x := by
    rcases le_total x ε with h|h
    · exact (hz x h).ge
    exact intervalIntegral.integral_nonneg_of_forall h fun _ => Real.smoothTransition.nonneg _
  refine ⟨η,contDiff_infty_iff_deriv.mpr ⟨fun x => (hd x).differentiableAt,he.symm ▸ hp⟩,
    ?_,by rw [he]; exact fun _ => Real.smoothTransition.nonneg _,hz,hn,?_,?_⟩
  · rw [he]
    exact fun _ _ h => Real.smoothTransition.monotone
      (div_le_div_of_nonneg_right (sub_le_sub_right h _) hε.le)
  · intro x hx
    rcases le_total x ε with h|h
    · rwa [hz x h]
    have hu := intervalIntegral.integral_mono_on (μ := volume) h (hp.continuous.intervalIntegrable _ _)
      (intervalIntegrable_const (c := (1 : ℝ))) (fun _ _ => Real.smoothTransition.le_one _)
    simp only [intervalIntegral.integral_const,smul_eq_mul,mul_one] at hu
    exact hu.trans (sub_le_self _ hε.le)
  intro x
  rcases le_total x (2*ε) with h|h
  · exact (sub_nonpos.mpr h).trans (hn x)
  have heq : (∫ y in 2*ε..x, p y) = ∫ _y in 2*ε..x, (1 : ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le h]
    intro y hy
    exact Real.smoothTransition.one_of_one_le ((le_div_iff₀ hε).mpr (by linarith [hy.1]))
  have ha := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hp.continuous.intervalIntegrable ε (2*ε)) (hp.continuous.intervalIntegrable (2*ε) x)
  rw [heq,intervalIntegral.integral_const,smul_eq_mul,mul_one] at ha
  exact (le_add_of_nonneg_left (hn (2*ε))).trans_eq ha

lemma operator_convex {n : ℕ} {A : Principal n} (v : Coord n)
    (hA : ∀ w : Coord n, 0 ≤ ∑ i, ∑ j, A i j * (w i * w j))
    {φ : Coord n → ℝ} {z : Coord n} (hφ : ContDiffAt ℝ ∞ φ z)
    {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hm : Monotone (deriv η)) :
    deriv η (φ z) * operator A v φ z ≤ operator A v (η ∘ φ) z := by
  let L := fderiv ℝ φ
  let w : Coord n := WithLp.toLp 2 (fun i => L z (EuclideanSpace.single i 1))
  have hd := hη.differentiable (by simp)
  have hdd := (contDiff_infty_iff_deriv.mp hη).2.differentiable (by simp)
  have he : fderiv ℝ (η ∘ φ) =ᶠ[𝓝 z] fun y => deriv η (φ y) • L y := by
    filter_upwards [(hφ.of_le (m := 1) (by simp)).eventually (by simp)] with y hy
    exact ((hd (φ y)).hasDerivAt.comp_hasFDerivAt y
      (hy.differentiableAt (by simp)).hasFDerivAt).fderiv
  have hD := (hdd (φ z)).hasDerivAt.comp_hasFDerivAt z
    (hφ.differentiableAt (by simp)).hasFDerivAt
  have hL : DifferentiableAt ℝ L z :=
    (hφ.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have he' : operator A v (η ∘ φ) z = deriv η (φ z) * operator A v φ z +
      deriv (deriv η) (φ z) * (∑ i, ∑ j, A i j * (w i * w j)) := by
    unfold operator contract
    have hD2 := fderiv_fun_smul hD.differentiableAt hL
    rw [hD.fderiv] at hD2
    simp only [Function.comp_def] at hD2
    rw [he.fderiv_eq, he.eq_of_nhds,hD2]
    simp only [add_apply,ContinuousLinearMap.smulRight_apply,
      smul_apply,smul_eq_mul, mul_add,Finset.mul_sum]
    rw [add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp only [w,L]
    ring
  rw [he']
  exact le_add_of_nonneg_right (mul_nonneg hm.deriv_nonneg (hA w))


open KernelInterior WeakCylinders
open scoped InnerProductSpace
variable {o : M} {r : ℝ}

def clip (b s : ℝ) := min b (-s)
def loc (M : Manifold) (b : ℝ) (z : Point M.dim) : X M × ℝ := (z.2.ofLp,clip b z.1)
def diffusion (g : ℝ → RiemannianMetric M) (o : M) (b : ℝ) (z : Point M.dim) :=
  asDiffusion M ((mat g o (loc M b z))⁻¹ : Sq M)
def drift (g : ℝ → RiemannianMetric M) (o : M) (b : ℝ) (z : Point M.dim) : Coord M.dim :=
  WithLp.toLp 2 fun i => volumeDrift M (mat g o) i (loc M b z)

def centre (o : M) := (forget M).symm (chart o o)
def pull (o : M) (x : Coord M.dim) : M := (chart o).symm x.ofLp
def Op (g : ℝ → RiemannianMetric M) (o : M) (t : ℝ) (F : Coord M.dim → ℝ) (x : Coord M.dim) :=
  operator (mat g o (x.ofLp,t))⁻¹ ((forget M).symm (driftVec g o (x.ofLp,t))) F x

lemma fluxIdentity {w : WeakCylinders.Scalar M.dim} {z : Point M.dim}
    (hd : DifferentiableAt ℝ w z)
    (hs : ∀ᶠ y in 𝓝 z.2, DifferentiableAt ℝ w (z.1,y))
    (hw : ContDiffAt ℝ ∞ (fun y => w (z.1,y)) z.2)
    (ha : ∀ i j, DifferentiableAt ℝ
      (fun y => (mat g o (y,clip b z.1))⁻¹ i j) z.2.ofLp) :
    Op g o (clip b z.1) (fun y => w (z.1,y)) z.2 =
      (∑ i, fderiv ℝ (fun y => diffusion g o b (z.1,y) (spaceGradient w (z.1,y)) i)
        z.2 (EuclideanSpace.basisFun (Fin M.dim) ℝ i)) +
        ⟪drift g o b z,spaceGradient w z⟫_ℝ := by
  let t := clip b z.1
  let v : X M × ℝ → ℝ := fun p => w (z.1,(forget M).symm p.1)
  let p := loc M b z
  have hv : ContDiffAt ℝ ∞ (fun y => v (y,p.2)) p.1 :=
    hw.comp p.1 (f := (forget M).symm) (forget M).symm.contDiff.contDiffAt
  have he : traceFlux M (mat g o) v p =
      ∑ i, fderiv ℝ (fun y => diffusion g o b (z.1,y) (spaceGradient w (z.1,y)) i)
        z.2 (EuclideanSpace.basisFun (Fin M.dim) ℝ i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    let L := (forget M).toContinuousLinearMap
    have hdf := (flux_diff (P := mat g o) (v := v) (z := p) hv ha)
    have hi := (differentiableAt_pi.mp hdf i).hasFDerivAt.comp z.2 L.hasFDerivAt
    have eq : (fun y => diffusion g o b (z.1,y) (spaceGradient w (z.1,y)) i) =ᶠ[𝓝 z.2]
        (fun x => flux M (mat g o) v t x i) ∘ L := by
      filter_upwards [hs] with y hy
      change _ = ∑ j, (mat g o (y.ofLp,t))⁻¹ i j * spatialRate M v j (y.ofLp,t)
      change ∑ j, (mat g o (y.ofLp,t))⁻¹ i j * spaceGradient w (z.1,y) j = _
      apply Finset.sum_congr rfl
      intro j _
      rw [← boxGradient hy]
      rfl
    rw [eq.fderiv_eq,EuclideanSpace.basisFun_apply]
    exact (DFunLike.congr_fun hi.fderiv (PiLp.single 2 i 1)).symm
  rw [← he,trace_expand hv ha,real_inner_comm,EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
  change operator _ _ ((fun y => v (y,p.2)) ∘ forget M) ((forget M).symm p.1) = _
  unfold operator contract
  rw [linear_part]
  simp only [second _ _ hv,driftVec,heatOperator,add_mul,Finset.sum_add_distrib,
    drift,dotProduct,← boxGradient hd]
  rw [add_comm,← add_assoc]
  rfl

structure Window (g : ℝ → RiemannianMetric M) (a b : ℝ) (o : M) (D : Set M) where
  U : Set (X M)
  opened : IsOpen U
  sub : U ⊆ (chart o).target
  image : MapsTo (chart o).symm U D
  metric : MetricBounds M (U ×ˢ Icc a b) (fun _ => mat g o)
  r : ℝ
  pos : 0 < r
  valid : ∀ x ∈ Metric.ball (centre o) r, x.ofLp ∈ U
  l : ℝ
  L : ℝ
  d : ℝ
  m : ℝ
  hl : 0 < l
  hL : l ≤ L
  hd : 0 ≤ d
  hm : 0 < m
  density : ∀ y ∈ U, ∀ t ∈ Icc a b, m ≤ Real.sqrt (mat g o (y,t)).det
  coeff : ∀ t ∈ Ico a b, Coefficients (Q r (-t,centre o)) l L d
    (diffusion g o b) (drift g o b)

variable (W : Window g a b o D)
include W in
/-- Pass from the pointwise chart inequality to the divergence formulation for iteration. -/
lemma weakForm {t : ℝ} (ht : t ∈ Ico a b) (w : WeakCylinders.Scalar M.dim)
    (hc : ContinuousOn w (cylinder W.r (-t,centre o)))
    (hn : ∀ z ∈ cylinder W.r (-t,centre o), 0 ≤ w z)
    (hw : ContDiffOn ℝ ∞ w (Q W.r (-t,centre o)))
    (hr : ∀ z ∈ Q W.r (-t,centre o), fderiv ℝ w z (1,0) ≤
      Op g o (clip b z.1) (fun y => w (z.1,y)) z.2) :
    heatSubsolution W.r W.l W.L (W.r*W.d) 0 (-t,centre o) w := by
  let J := Ioo (-t-W.r^2) (-t)
  let B := Metric.ball (centre o) W.r
  have ho : IsOpen (J ×ˢ B) := isOpen_Ioo.prod Metric.isOpen_ball
  have ha (s : ℝ) (hs : s ∈ J) (i j : Fin M.dim) :
      ContDiffOn ℝ ∞ (fun y => (mat g o (y,clip b s))⁻¹ i j) W.U := by
    obtain ⟨_,h⟩ := (W.metric.inv i j).smooth.exists
    have he : clip b s ∈ Icc a b := ⟨le_min (ht.1.trans ht.2.le)
      (by linarith [hs.2, ht.1]),min_le_left _ _⟩
    exact h.comp (contDiffOn_id.prodMk contDiffOn_const) (fun _ hy => ⟨hy,he⟩)
  have hw' := hw.of_le (m := 1) (by simp)
  have hd (z) (hz : z ∈ J ×ˢ B) := (hw.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)
  refine ⟨hc,hn,_,_,W.d,0,le_rfl,le_rfl,by simp,W.coeff t ht,
    spaceGradient w,energy_of_smooth ho _ hw',?_⟩
  intro φ hp hφ
  let e := EuclideanSpace.basisFun (Fin M.dim) ℝ
  let P := fun i s y => diffusion g o b (s,y) (spaceGradient w (s,y)) i
  refine slice_residual isOpen_Ioo Metric.isOpen_ball hw' e P ?_ ?_ ?_ hp hφ
  · intro s hs i
    change ContDiffOn ℝ 1 (fun y => ∑ j, (mat g o (y.ofLp,clip b s))⁻¹ i j *
      spaceGradient w (s,y) j) B
    apply ContDiffOn.sum
    intro j _
    apply (((ha s hs i j).comp PiLp.contDiff_ofLp.contDiffOn W.valid).of_le (by simp)).mul
    simp_rw [← EuclideanSpace.inner_basisFun_real, gradient_pair]
    exact (((hw.fderiv_of_isOpen ho (m := 1) (by simp)).clm_apply contDiffOn_const).comp
      (contDiffOn_const.prodMk contDiffOn_id) (fun _ hy => ⟨hs,hy⟩))
  · intro z hz T
    let S := T.comp (ContinuousLinearMap.inr ℝ ℝ (Space M.dim))
    have he := congrArg S (e.sum_repr (diffusion g o b z (spaceGradient w z)))
    simp only [map_sum,map_smul,smul_eq_mul] at he
    exact he.symm
  intro z hz
  rw [zero_mul,add_zero]
  apply (hr _ hz).trans_eq
  refine fluxIdentity (hd z hz) ?_ ?_ ?_
  · filter_upwards [Metric.isOpen_ball.mem_nhds hz.2] with y hy
    exact hd _ ⟨hz.1,hy⟩
  · exact ((hw.contDiffAt (ho.mem_nhds hz)).comp z.2 (f := fun y => (z.1,y))
      (contDiffAt_const.prodMk contDiffAt_id))
  exact fun i j => ((ha _ hz.1 i j).contDiffAt
    (W.opened.mem_nhds (W.valid _ hz.2))).differentiableAt (by simp)

lemma window_exists (d : Domain D q) (hg : IsFlow g (Icc a b)) (hab : a < b)
    {E : Set M} (ho : IsOpen E) (hx : o ∈ E) : Nonempty (Window g a b o E) := by
  have hi : M.model.IsInteriorPoint o :=
    (M.model.isInteriorPoint_iff_not_isBoundaryPoint o).mpr (by
      change o ∉ M.model.boundary M
      simp [d.ambient])
  have ht : (chart o).target ∈ 𝓝 (chart o o) := mem_interior_iff_mem_nhds.mp
    ((ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (I := M.model) (n := ∞)
      (by simp) (chart_mem_atlas _ o) (mem_chart_source _ o)).mp hi)
  have hu : (chart o).symm ⁻¹' E ∈ 𝓝 (chart o o) :=
    ((continuousOn_extChartAt_symm o).continuousAt ht).preimage_mem_nhds
      (ho.mem_nhds (by rw [(chart o).left_inv (mem_extChartAt_source o)]; exact hx))
  obtain ⟨R,hR,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem ht hu)
  have hsub := hs.trans inter_subset_left
  let U := Metric.ball (chart o o) R
  have hU : IsOpen U := Metric.isOpen_ball
  have H : U ⊆ (chart o).target := Metric.ball_subset_closedBall.trans hsub
  have hb := bounds hg hab hR hsub
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp
    ((forget M).continuous.continuousAt (x := centre o) |>.preimage_mem_nhds
      (show U ∈ 𝓝 ((forget M) (centre o)) by
        rw [centre,ContinuousLinearEquiv.apply_symm_apply]; exact Metric.ball_mem_nhds _ hR))
  obtain ⟨l,hl,hl1,he⟩ := uniform_inverse_elliptic (M := M)
    ((isCompact_closedBall (chart o o) R).prod (isCompact_Icc (a := a) (b := b)))
    (fun _ => mat g o) (mat g o)
    (fun z hz => chartPositive (g z.2) (hsub hz.1))
    (fun _ z hz => (chartPositive (g z.2) (hsub hz.1)).isHermitian)
    (fun j k => (entries hg o j k).continuousOn.mono (Set.prod_mono hsub (Subset.refl _)))
    (fun _ _ => Metric.tendstoUniformlyOn_iff.mpr fun ε hε =>
      Eventually.of_forall fun _ _ _ => by simpa using hε)
  obtain ⟨_,he'⟩ := he.exists
  obtain ⟨m,hm,hdet⟩ := hb.lower
  obtain ⟨_,hdet'⟩ := hdet.exists
  let K := U ×ˢ Icc a b
  obtain ⟨L,hL,hL'⟩ := JetBounds.finite_bounds
    (P := fun j C _ => ∀ z ∈ K, ‖volumeDrift M (mat g o) j z‖ ≤ C)
    (fun j => (hb.drift hU j).values)
    (fun _ _ _ _ hbc hh z hz => (hh z hz).trans hbc)
  obtain ⟨_,hbound⟩ := hL'.exists
  let B := Real.sqrt (∑ _ : Fin M.dim, L^2)
  refine ⟨⟨U,hU,H,fun _ hy => (hs (Metric.ball_subset_closedBall hy)).2,hb,
    r,hr,fun _ hy => hr' hy,l,l⁻¹,B,Real.sqrt m,hl,hl1.trans (one_le_inv₀ hl |>.mpr hl1),
    sqrt_nonneg _,sqrt_pos.mpr hm,fun y hy t h => sqrt_le_sqrt (hdet' (y,t) ⟨hy,h⟩),?_⟩⟩
  intro t h
  have hp : Continuous (loc M b) :=
    ((PiLp.continuous_ofLp _ _).comp continuous_snd).prodMk
      (continuous_const.min continuous_fst.neg)
  have hmap : MapsTo (loc M b) (Q r (-t,centre o)) K := by
    intro z hz
    have hzt : z.1 < -t := hz.1.2
    exact ⟨hr' hz.2,le_min hab.le (by linarith [h.1]),min_le_left _ _⟩
  have hA : ContinuousOn (fun z => ((mat g o z)⁻¹ : Sq M)) K := by
    apply continuousOn_pi.mpr
    intro i
    apply continuousOn_pi.mpr
    intro j
    obtain ⟨_,hh⟩ := (hb.inv i j).smooth.exists
    exact hh.continuousOn
  have hB : ContinuousOn (fun z j => volumeDrift M (mat g o) j z) K := by
    apply continuousOn_pi.mpr
    intro j
    obtain ⟨_,hh⟩ := (hb.drift hU j).smooth.exists
    exact hh.continuousOn
  have hq := (openQ r (-t,centre o)).measurableSet
  refine ⟨hl,hl1.trans ((one_le_inv₀ hl).mpr hl1),sqrt_nonneg _,
    ((asDiffusion M).continuous_of_finiteDimensional.comp_continuousOn
      (hA.comp hp.continuousOn hmap)).aestronglyMeasurable hq,
    ((PiLp.continuous_toLp _ _).comp_continuousOn
      (hB.comp hp.continuousOn hmap)).aestronglyMeasurable hq,?_⟩
  filter_upwards [ae_restrict_mem hq] with z hz
  have hz' := hmap hz
  refine ⟨?_,diffusion_bounds (he' _ ⟨Metric.ball_subset_closedBall hz'.1,hz'.2⟩)⟩
  rw [EuclideanSpace.norm_eq]
  exact sqrt_le_sqrt (Finset.sum_le_sum fun j _ =>
    pow_le_pow_left₀ (norm_nonneg _) (hbound j _ hz') 2)

variable {E : Set M} {V : ∀ t, Volume (g t)}

lemma chartMass (W : Window g a b o E) (hD : IsOpen D) (hsub : W.U ⊆ (chart o).symm ⁻¹' D)
    {t : ℝ} (ht : t ∈ Icc a b) (f : M → ℝ)
    (hn : ∀ x ∈ D, 0 ≤ f x)
    (hi : Integrable f ((V t).measure.μ.restrict D))
    (hm : (∫ x in D, f x ∂(V t).measure.μ) ≤ 1) :
    (∫⁻ x in Metric.ball (centre o) W.r, ENNReal.ofReal (W.m * f (pull o x))) ≤ 1 := by
  classical
  let F := D.indicator f
  have hμ : (∫⁻ x, ENNReal.ofReal (F x) ∂(V t).measure.μ) ≤ 1 := by
    have he : (fun x => ENNReal.ofReal (F x)) = D.indicator (fun x => ENNReal.ofReal (f x)) := by
      ext x
      by_cases hx : x ∈ D <;> simp [F,hx]
    rw [he,lintegral_indicator hD.measurableSet,← ofReal_integral_eq_lintegral_ofReal hi
      ((ae_restrict_mem hD.measurableSet).mono fun x hx => hn x hx)]
    simpa using ENNReal.ofReal_le_ofReal hm
  let H := fun y : X M => ENNReal.ofReal (rho (V t).density o ((chart o).symm y)) *
    ENNReal.ofReal (F ((chart o).symm y))
  have he : (∫⁻ x in (forget M) ⁻¹' W.U, H x.ofLp) = ∫⁻ y in W.U, H y :=
    ((PiLp.volume_preserving_ofLp _).restrict_preimage W.opened.measurableSet).lintegral_comp_emb
      (MeasurableEquiv.toLp 2 (X M)).symm.measurableEmbedding H
  refine le_trans ?_ (he.le.trans ((lintegral_mono_set W.sub).trans
    ((chart_mass (V t) F o (rho_cont _ _)).trans hμ)))
  refine le_trans ?_ (lintegral_mono_set (show Metric.ball (centre o) W.r ⊆
    (forget M) ⁻¹' W.U from fun _ hx => W.valid _ hx))
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
  have hy := W.valid _ hx
  unfold H F pull
  rw [indicator_of_mem (show (chart o).symm x.ofLp ∈ D from hsub hy),
    rho_chart _ ((chart o).map_target (W.sub hy)), ENNReal.ofReal_mul W.hm.le]
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (W.density _ hy _ ht)) zero_le

lemma meanBound :
    ∃ C : ℝ, ∀ t ∈ Ico a b, ∀ w : WeakCylinders.Scalar M.dim,
      heatSubsolution W.r W.l W.L (W.r*W.d) 0 (-t,centre o) w →
      (∀ s ∈ Ioo (-t-W.r^2) (-t),
        (∫⁻ x in Metric.ball (centre o) W.r, ENNReal.ofReal (W.m * w (s,x))) ≤ 1) →
      ∀ x ∈ Metric.ball (centre o) (W.r/2), w (-t,x) ≤ C := by
  obtain ⟨C,hC,h⟩ := meanValue_theorem _ _ _ _ 0 _ W.hl W.hL
    (mul_nonneg W.pos.le W.hd) le_rfl W.hm
  have hr := W.pos
  refine ⟨C / W.r^(M.dim+2) * W.r^2,fun t ht w hw hm x hx => ?_⟩
  let c : Point M.dim := (-t,centre o)
  have hmeas : AEMeasurable (fun z => W.m * w z) (measureOn (Q W.r c)) :=
    (continuousOn_const.mul (hw.1.mono (inside W.pos le_rfl))).aemeasurable
      (openQ _ _).measurableSet
  have hmass : weightedMass W.r c (fun _ => W.m) w ≤ ENNReal.ofReal (W.r^2) := by
    unfold weightedMass measureOn Q
    unfold measureOn Q at hmeas
    rw [← Measure.prod_restrict] at hmeas
    rw [← Measure.prod_restrict, lintegral_prod _ hmeas.ennreal_ofReal]
    apply le_trans (b := ∫⁻ _s in Ioo (c.1-W.r^2) c.1, (1 : ℝ≥0∞))
    · apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact hm _ hs
    rw [setLIntegral_const,Real.volume_Ioo,sub_sub_cancel,one_mul]
  have hh := h W.r c (fun _ => W.m) w hr (fun _ _ => le_rfl) hw (-t,x)
    ⟨⟨sub_lt_self _ (by positivity),le_rfl⟩,hx⟩
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ENNReal.ofReal_mul (by positivity)]
  exact hh.trans (mul_le_mul_of_nonneg_left hmass zero_le)

structure Cut (η : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ η
  convex : Monotone (deriv η)
  inc : ∀ x, 0 ≤ deriv η x
  zero : ∀ x ≤ 1, η x = 0
  nn : ∀ x, 0 ≤ η x
  upper : ∀ x, 0 ≤ x → η x ≤ x
  lower : ∀ x, x - 2 ≤ η x

def damp (b C : ℝ) (u : ℝ → M → ℝ) (o : M) (z : Point M.dim) :=
  exp (C * (clip b z.1 - b)) * u (clip b z.1) (pull o z.2)

variable {η : ℝ → ℝ} {C : ℝ} {p : ℝ → M → ℝ}

lemma pull_smooth (W : Window g a b o E) :
    ContMDiffOn 𝓘(ℝ, Coord M.dim) M.model ∞ (pull o) (Metric.ball (centre o) W.r) :=
  (contMDiffOn_extChartAt_symm o).comp (forget M).contDiff.contMDiff.contMDiffOn
    (fun _ hx => W.sub (W.valid _ hx))

lemma clip_mem {s t : ℝ} (ht : t ∈ Ico a b) (hs : s ≤ -t) : clip b s ∈ Icc a b :=
  ⟨le_min (ht.1.trans ht.2.le) (by linarith [ht.1]),min_le_left _ _⟩

lemma damp_cont (W : Window g a b o E) (hs : E ⊆ D) (hp : Solution g a b D p)
    {t : ℝ} (ht : t ∈ Ico a b) :
    ContinuousOn (damp b C p o) (cylinder W.r (-t,centre o)) := by
  have hc : Continuous (fun z : Point M.dim => clip b z.1) := continuous_const.min continuous_fst.neg
  exact ((continuous_const.mul (hc.sub continuous_const)).rexp.continuousOn).mul
    (hp.bd.1.comp (hc.continuousOn.prodMk
      ((pull_smooth W).continuousOn.comp continuousOn_snd (fun _ hz => hz.2)))
      (fun _ hz => ⟨clip_mem ht hz.1.2,subset_closure (hs (W.image (W.valid _ hz.2)))⟩))

lemma damp_smooth (ho : IsOpen D) (W : Window g a b o E) (hs : E ⊆ D) (hp : Solution g a b D p)
    {z : Point M.dim} (hz : z.2 ∈ Metric.ball (centre o) W.r)
    (ht : -z.1 ∈ Ioo a b) : ContDiffAt ℝ ∞ (damp b C p o) z := by
  let H := fun y : Point M.dim => (-y.1,pull o y.2)
  have hH : ContMDiffAt 𝓘(ℝ, Point M.dim) (𝓘(ℝ, ℝ).prod M.model) ∞ H z :=
    contDiffAt_fst.neg.contMDiffAt.prodMk
      (((pull_smooth W).contMDiffAt (Metric.isOpen_ball.mem_nhds hz)).comp z
        contDiffAt_snd.contMDiffAt)
  have hm : Ico a b ×ˢ D ∈ 𝓝 (H z) := prod_mem_nhds
    (mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Ico_self)
    (ho.mem_nhds (hs (W.image (W.valid _ hz))))
  have h := ((hp.sm.contMDiffAt hm).comp z hH).contDiffAt
  have h' : ContDiffAt ℝ ∞ (fun y : Point M.dim => exp (C * (-y.1-b))) z := by fun_prop
  apply (h'.mul h).congr_of_eventuallyEq
  filter_upwards [continuous_fst.neg.continuousAt.preimage_mem_nhds
    (gt_mem_nhds ht.2)] with y hy
  simp [damp,clip,min_eq_right (show -y.1 < b from hy).le,H]

lemma pull_lap (W : Window g a b o E) (hs : E ⊆ D) (ho : IsOpen D)
    {x : Coord M.dim} (hx : x ∈ Metric.ball (centre o) W.r)
    {t : ℝ} (ht : t ∈ Icc a b) {f : M → ℝ} (hf : ScalarOn M D f) :
    ContDiffAt ℝ ∞ (f ∘ pull o) x ∧
    Op g o t (f ∘ pull o) x = laplacian (g t) f (pull o x) := by
  have hu := W.valid x hx
  have hD : pull o x ∈ D := hs (W.image hu)
  have hc := (pull_smooth W).contMDiffAt (Metric.isOpen_ball.mem_nhds hx)
  refine ⟨((hf.contMDiffAt (ho.mem_nhds hD)).comp x hc).contDiffAt,?_⟩
  obtain ⟨k,hk,he⟩ := extend_scalar ho hD hf
  have he' := he.comp_tendsto hc.continuousAt
  rw [lap_congr _ he]
  have h := lap W.opened W.sub hu W.metric ht hk
  unfold Op operator
  rw [he'.fderiv_eq,he'.fderiv.fderiv_eq]
  exact h

lemma damp_rate (W : Window g a b o E) (hs : E ⊆ D) (ho : IsOpen D)
    (hp : Solution g a b D p) (hn : ∀ t ∈ Ico a b, ∀ x ∈ D, 0 ≤ p t x)
    (hC : ∀ t ∈ Icc a b, ∀ x ∈ closure D, -scalar (g t) x ≤ C)
    {z : Point M.dim} (hz : z.2 ∈ Metric.ball (centre o) W.r)
    (ht : -z.1 ∈ Ioo a b) :
    fderiv ℝ (damp b C p o) z (1,0) ≤
      Op g o (clip b z.1) (fun y => damp b C p o (z.1,y)) z.2 := by
  let x := pull o z.2
  have hx : x ∈ D := hs (W.image (W.valid _ hz))
  have ht' := Ioo_subset_Ico_self ht
  have hd := ((damp_smooth (C := C) ho W hs hp hz ht).differentiableAt (by simp)).hasFDerivAt
  have h₁ := hd.comp_hasDerivAt z.1 ((hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2))
  have h₂ := (hp.rate _ ht' x hx).hasDerivAt
    (mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Ico_self)
  have h₃ := ((((hasDerivAt_id' z.1).neg.sub_const b).const_mul C).exp).mul
    (h₂.comp z.1 (hasDerivAt_id' z.1).neg)
  have h₄ := h₃.congr_of_eventuallyEq (f₁ := fun s => damp b C p o (s,z.2)) (by
    filter_upwards [continuous_id'.neg.continuousAt.preimage_mem_nhds (gt_mem_nhds ht.2)] with s h
    simp [damp,clip,min_eq_right (show -s < b from h).le,x])
  have he := h₁.unique h₄
  obtain ⟨hf,hl⟩ := pull_lap W hs ho hz (Ioo_subset_Icc_self ht) (spatial_slice hp.sm ht')
  let c := exp (C * (-z.1-b))
  have H : (fun y => damp b C p o (z.1,y)) = (fun y => c * (p (-z.1) ∘ pull o) y) := by
    ext y
    simp [damp,c,clip,min_eq_right ht.2.le]
  rw [H,show clip b z.1 = -z.1 from min_eq_right ht.2.le]
  have hsc := hC _ (Ioo_subset_Icc_self ht) x (subset_closure hx)
  have hle := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsc (hn _ ht' x hx))
    (exp_pos (C * (-z.1-b))).le
  unfold Op at hl ⊢
  rw [opScale _ _ hf, hl]
  refine he.le.trans ?_
  dsimp [c,x,Function.comp_def] at *
  linarith

/-- In reversed time s use the original solution at min(b,−s), damped to remove
the potential and composed with a smooth convex truncation. Where −s ≥ b the
truncation vanishes on a neighborhood, including at the joining time. -/
lemma cut_rate (W : Window g a b o E) (hs : E ⊆ D) (ho : IsOpen D)
    (hp : Solution g a b D p) (hn : ∀ t ∈ Ico a b, ∀ x ∈ D, 0 ≤ p t x)
    (hC : ∀ t ∈ Icc a b, ∀ x ∈ closure D, -scalar (g t) x ≤ C)
    (hη : Cut η) (hi : ∀ x ∈ E, p b x = 0)
    {t : ℝ} (ht : t ∈ Ico a b) {z : Point M.dim} (hz : z ∈ Q W.r (-t,centre o)) :
    let w := η ∘ damp b C p o
    ContDiffAt ℝ ∞ w z ∧ fderiv ℝ w z (1,0) ≤
      Op g o (clip b z.1) (fun y => w (z.1,y)) z.2 := by
  intro w
  have hx : z.2 ∈ Metric.ball (centre o) W.r := hz.2
  have hzt : z.1 < -t := hz.1.2
  by_cases he : -z.1 < b
  · have ht' : -z.1 ∈ Ioo a b := ⟨by linarith [ht.1],he⟩
    let F := damp b C p o
    let φ := fun y => F (z.1,y)
    have hf : ContDiffAt ℝ ∞ F z := damp_smooth ho W hs hp hx ht'
    have hφ : ContDiffAt ℝ ∞ φ z.2 :=
      hf.comp z.2 (f := fun y => (z.1,y)) (contDiffAt_const.prodMk contDiffAt_id)
    refine ⟨hη.smooth.contDiffAt.comp _ hf,?_⟩
    have hd := ((hη.smooth.differentiable (by simp)) (F z)).hasDerivAt.comp_hasFDerivAt z
      (hf.differentiableAt (by simp)).hasFDerivAt
    have hrate := mul_le_mul_of_nonneg_left (damp_rate W hs ho hp hn hC hx ht') (hη.inc (F z))
    have hA (v : Coord M.dim) : 0 ≤ ∑ i, ∑ j,
        (mat g o (loc M b z))⁻¹ i j * (v i * v j) := by
      have hpos := (chartPositive (g (clip b z.1)) (W.sub (W.valid _ hx))).inv
      have h := hpos.posSemidef.dotProduct_mulVec_nonneg v.ofLp
      simpa only [Matrix.mulVec,dotProduct,Finset.mul_sum,star_trivial,mul_left_comm,mul_assoc,
        mat,loc,Matrix.of_apply] using h
    have hop := operator_convex ((forget M).symm (driftVec g o (loc M b z))) hA hφ
      hη.smooth hη.convex
    exact (DFunLike.congr_fun hd.fderiv (1,0)).le.trans (hrate.trans hop)
  have hc := (damp_cont (C := C) W hs hp ht).continuousAt
    (mem_of_superset ((openQ _ _).mem_nhds hz) (inside W.pos le_rfl))
  have hf0 : damp b C p o z = 0 := by
    simp only [damp,clip,min_eq_left (le_of_not_gt he),pull,hi _ (W.image (W.valid _ hx)),mul_zero]
  have h0 : w =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [hc.preimage_mem_nhds (gt_mem_nhds (show damp b C p o z < 1 by
      rw [hf0]; norm_num))] with y hy
    exact hη.zero _ (show damp b C p o y < 1 from hy).le
  have h₀ : (fun y => w (z.1,y)) =ᶠ[𝓝 z.2] fun _ => 0 :=
    h0.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt
  refine ⟨contDiffAt_const.congr_of_eventuallyEq h0,?_⟩
  unfold Op operator
  rw [h0.fderiv_eq,h₀.fderiv_eq,h₀.fderiv.fderiv_eq]
  simp [contract]

/-- A fixed radius suffices even at times approaching b. The extended part
contributes no mass and removing the truncation costs an additive constant. -/
lemma patchEstimate (W : Window g a b o E) (hs : E ⊆ D) (ho : IsOpen D)
    (hC0 : 0 ≤ C) (hC : ∀ t ∈ Icc a b, ∀ x ∈ closure D, -scalar (g t) x ≤ C)
    (V : ∀ t, Volume (g t)) :
    ∃ B : ℝ, ∀ p : ℝ → M → ℝ, Solution g a b D p →
      (∀ t ∈ Ico a b, ∀ x ∈ D, 0 ≤ p t x) →
      (∀ t ∈ Ico a b, Integrable (p t) ((V t).measure.μ.restrict D)) →
      (∀ t ∈ Ico a b, (∫ x in D, p t x ∂(V t).measure.μ) ≤ 1) →
      (∀ x ∈ E, p b x = 0) →
      ∀ t ∈ Ico a b, ∀ x ∈ Metric.ball (centre o) (W.r/2), p t (pull o x) ≤ B := by
  obtain ⟨η,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := smooth_positive_part zero_lt_one
  have hη : Cut η := ⟨h₁,h₂,h₃,h₄,h₅,h₆,by simpa using h₇⟩
  obtain ⟨L,hL⟩ := meanBound W
  refine ⟨(L+2)/exp (C*(a-b)),fun p hp hn hi hm h0 t ht x hx => ?_⟩
  let w := η ∘ damp b C p o
  have hc {z} (hz : z ∈ Q W.r (-t,centre o)) := cut_rate W hs ho hp hn hC hη h0 ht hz
  have hw : heatSubsolution W.r W.l W.L (W.r*W.d) 0 (-t,centre o) w := by
    apply weakForm W ht w (h₁.continuous.comp_continuousOn (damp_cont W hs hp ht))
      (fun z _ => hη.nn _)
    · exact fun z hz => (hc hz).1.contDiffWithinAt
    exact fun z hz => (hc hz).2
  have hsli : ∀ s ∈ Ioo (-t-W.r^2) (-t),
      (∫⁻ y in Metric.ball (centre o) W.r, ENNReal.ofReal (W.m * w (s,y))) ≤ 1 := by
    intro s hst
    have hs' := clip_mem ht hst.2.le
    rcases hs'.2.eq_or_lt with he|he
    · have hz : ∀ y ∈ Metric.ball (centre o) W.r, ENNReal.ofReal (W.m * w (s,y)) = 0 := by
        intro y hy
        have hy' : p b (pull o y) = 0 := h0 _ (W.image (W.valid _ hy))
        simp only [w,Function.comp_apply,damp,he,hy',mul_zero,hη.zero 0 zero_le_one,ENNReal.ofReal_zero]
      rw [setLIntegral_congr_fun (g := fun _ => 0) Metric.isOpen_ball.measurableSet hz]
      simp
    have hst' : clip b s ∈ Ico a b := ⟨hs'.1,he⟩
    refine le_trans ?_ (chartMass (V := V) W ho (fun _ hy => hs (W.image hy)) hs'
      (p _) (hn _ hst') (hi _ hst') (hm _ hst'))
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with y hy
    have hnn : 0 ≤ p (clip b s) (pull o y) := hn _ hst' _ (hs (W.image (W.valid _ hy)))
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      ((hη.upper _ (mul_nonneg (exp_pos _).le hnn)).trans
        (mul_le_of_le_one_left hnn (exp_le_one_iff.mpr
          (mul_nonpos_of_nonneg_of_nonpos hC0 (sub_nonpos.mpr hs'.2))))) W.hm.le)
  have hh := (hη.lower (damp b C p o (-t,x))).trans (hL t ht w hw hsli _ hx)
  simp only [damp,clip,neg_neg,min_eq_right ht.2.le] at hh
  have hx' := Metric.ball_subset_ball (half_le_self W.pos.le) hx
  have hnn : 0 ≤ p t (pull o x) := hn t ht _ (hs (W.image (W.valid _ hx')))
  rw [le_div_iff₀ (exp_pos _),mul_comm]
  exact (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (sub_le_sub_right ht.1 b) hC0)) hnn).trans (by linarith)

/-- A finite chart cover gives one bound on the compact set for the tail of the sequence. -/
lemma interiorBound (d : Domain D q) (hg : IsFlow g (Icc a b)) (hab : a < b)
    (V : ∀ t, Volume (g t)) (hu : ∀ n, Solution g a b D (u n))
    (hn : ∀ n t, t ∈ Ico a b → ∀ x ∈ D, 0 ≤ u n t x)
    (hi : ∀ n t, t ∈ Ico a b → Integrable (u n t) ((V t).measure.μ.restrict D))
    (hm : ∀ n t, t ∈ Ico a b → (∫ x in D, u n t x ∂(V t).measure.μ) ≤ 1)
    {f : ℕ → M → ℝ} (he : ∀ n, EqOn (u n b) (f n) D)
    (hs : ∀ U ∈ 𝓝 q, ∀ᶠ n in atTop, tsupport (f n) ⊆ U) :
    InteriorBound a b D q u := by
  intro K hc hK hq
  obtain ⟨C,hC0,hC⟩ := scalarBound d hg hab
  obtain ⟨β,_,hβ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := M.model) q).mem_iff.mp
    (hc.isClosed.isOpen_compl.mem_nhds hq)
  let E := D \ tsupport β
  have ho : IsOpen E := d.opened.sdiff (isClosed_tsupport β)
  have heK : K ⊆ E := fun y hy => ⟨hK hy,fun h => hβ h hy⟩
  have hbp : tsupport β ∈ 𝓝 q := by
    filter_upwards [β.eventuallyEq_one] with y hy
    exact subset_tsupport _ (show β y ≠ 0 by rw [show β y = 1 from hy]; norm_num)
  have aux (x : M) (hx : x ∈ K) :
      ∃ U ∈ 𝓝 x, ∃ L : ℝ, ∀ n, tsupport (f n) ⊆ tsupport β →
      ∀ t ∈ Ico a b, ∀ y ∈ U, u n t y ≤ L := by
    obtain ⟨W⟩ := window_exists d hg hab ho (heK hx)
    obtain ⟨L,hL⟩ := patchEstimate W sdiff_subset d.opened hC0 hC V
    let F := fun y => (forget M).symm (chart x y)
    have hF : ContinuousAt F x := (forget M).symm.continuous.continuousAt.comp
      ((continuousOn_extChartAt x).continuousAt (extChartAt_source_mem_nhds x))
    refine ⟨_,inter_mem (extChartAt_source_mem_nhds (I := M.model) x)
      (hF.preimage_mem_nhds (Metric.ball_mem_nhds (F x) (half_pos W.pos))),L,?_⟩
    intro n hfn t ht y hy
    have hz : ∀ z ∈ E, u n b z = 0 := by
      intro z hz
      rw [he n hz.1]
      exact not_ne_iff.mp fun h => hz.2 (hfn (subset_tsupport _ h))
    have h := hL _ (hu n) (hn n) (hi n) (hm n) hz t ht (F y) hy.2
    have hy' : pull x (F y) = y := (chart x).left_inv hy.1
    rwa [hy'] at h
  choose U hU L hL using aux
  obtain ⟨s,hcover⟩ := hc.elim_nhds_subcover' U hU
  obtain ⟨B,hB⟩ := (s.finite_toSet.image (fun x : K => L x x.2)).bddAbove
  refine ⟨B,?_⟩
  filter_upwards [hs _ hbp] with n hn'
  intro t ht y hy
  obtain ⟨x,hx,hxy⟩ := mem_iUnion₂.mp (hcover hy)
  exact (hL x x.2 n hn' t ht y hxy).trans (hB ⟨x,hx,rfl⟩)

end Boundary

theorem boundary_limit : boundaryLimitSpec := by
  intro M g a b hab hg V D q d u f hbd hsm hr hn hi hm he _ hs v hv hvs
  have hu : ∀ n, Boundary.Solution g a b D (u n) := fun n => ⟨hbd n,hsm n,hr n⟩
  exact Boundary.limit_of_interiorBound d hg hab hu
    (Boundary.interiorBound d hg hab V hu hn hi hm he hs) hn he hs hv hvs

end IndexGeometry.GEO12.DirichletKernels

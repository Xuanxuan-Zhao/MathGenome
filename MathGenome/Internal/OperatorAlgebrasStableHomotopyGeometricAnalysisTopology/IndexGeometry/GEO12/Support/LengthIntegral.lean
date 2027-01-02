import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.TensorCalculus
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.LengthIntegral
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SpatialTimeDerivative
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.TangentCone.Prod

noncomputable section
open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter
namespace IndexGeometry.GEO12.Support.LengthIntegral
section Analysis
variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {S : Set E} {b : ℝ} {G : ℝ × E → V}

omit [NormedSpace ℝ E] [NormedSpace ℝ V] in
private lemma slice {x : E} (hx : x ∈ S)
    (hc : ContinuousOn G (Icc 0 b ×ˢ S)) :
    IntegrableOn (fun r => G (r,x)) (Icc 0 b) :=
  (hc.comp (continuousOn_id.prodMk continuousOn_const)
    (show MapsTo (fun r => (r,x)) (Icc 0 b) (Icc 0 b ×ˢ S) from
      fun _ hr => ⟨hr,hx⟩)).integrableOn_Icc

private def partialD (S : Set E) (b : ℝ) (G : ℝ × E → V) (p : ℝ × E) :=
  (fderivWithin ℝ G (Icc 0 b ×ˢ S) p).comp (ContinuousLinearMap.inr ℝ ℝ E)

private lemma pdSmooth (hb : 0 < b) (hu : UniqueDiffOn ℝ S)
    (h : ContDiffOn ℝ ∞ G (Icc 0 b ×ˢ S)) :
    ContDiffOn ℝ ∞ (partialD S b G) (Icc 0 b ×ˢ S) :=
  ((contDiffOn_infty_iff_fderivWithin ((uniqueDiffOn_Icc hb).prod hu)).mp h).2.clm_comp
    contDiffOn_const

-- Uniform continuity of the spatial derivative controls the Taylor remainder
-- at every parameter, including both ends of the interval.
private lemma intD (hb : 0 < b) (hk : IsCompact S) (hs : Convex ℝ S)
    (hu : UniqueDiffOn ℝ S) (h : ContDiffOn ℝ ∞ G (Icc 0 b ×ˢ S))
    {x : E} (hx : x ∈ S) :
    HasFDerivWithinAt (fun y => ∫ r in Icc 0 b, G (r,y))
      (∫ r in Icc 0 b, partialD S b G (r,x)) S x := by
  let D := partialD S b G
  have hd : ContinuousOn D (Icc 0 b ×ˢ S) := (pdSmooth hb hu h).continuousOn
  have hd' (r) (hr : r ∈ Icc 0 b) (z) (hz : z ∈ S) :
      HasFDerivWithinAt (fun y => G (r,y)) (D (r,z)) S z := by
    exact ((h.differentiableOn (by simp) (r,z) ⟨hr,hz⟩).hasFDerivWithinAt.comp z
      (((hasFDerivAt_const r z).prodMk (hasFDerivAt_id (𝕜 := ℝ) z)).hasFDerivWithinAt)
      (fun _ hy => ⟨hr,hy⟩))
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ,hδ,hclose⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod hk).uniformContinuousOn_of_continuous hd) (c/b) (div_pos hc hb)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hδ)]
    with y hy hxy
  have hi := slice hx hd
  have hi' : IntegrableOn (fun r => D (r,x) (y-x)) (Icc 0 b) :=
    ((hd.clm_apply continuousOn_const).comp
      (continuousOn_id.prodMk continuousOn_const)
      (show MapsTo (fun r => (r,x)) (Icc 0 b) (Icc 0 b ×ˢ S) from
        fun _ hr => ⟨hr,hx⟩)).integrableOn_Icc
  rw [ContinuousLinearMap.integral_apply hi, ← integral_sub (slice hy h.continuousOn)
    (slice hx h.continuousOn), ← integral_sub (f := fun r => G (r,y) - G (r,x))
      ((slice hy h.continuousOn).sub (slice hx h.continuousOn)) hi']
  refine le_trans (norm_setIntegral_le_of_norm_le_const (C := c / b * ‖y-x‖)
    measure_Icc_lt_top ?_) ?_
  · intro r hr
    apply (hs.inter (convex_ball x δ)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (f' := fun z => D (r,z)) (fun z hz => (hd' r hr z hz.1).mono inter_subset_left)
      _ ⟨hx,Metric.mem_ball_self hδ⟩ ⟨hy,hxy⟩
    intro z hz
    rw [← dist_eq_norm]
    exact (hclose (r,z) ⟨hr,hz.1⟩ (r,x) ⟨hr,hx⟩ (by
      simpa [Prod.dist_eq, hδ] using (Metric.mem_ball.mp hz.2))).le
  · simp only [Real.volume_real_Icc_of_le hb.le, sub_zero]
    exact le_of_eq (by field_simp)

-- The induction changes the codomain to a space of continuous linear maps.
private lemma intSmooth (hb : 0 < b) (hk : IsCompact S) (hs : Convex ℝ S)
    (hu : UniqueDiffOn ℝ S) (n : ℕ) :
    ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
      {g : ℝ × E → W}, ContDiffOn ℝ ∞ g (Icc 0 b ×ˢ S) →
      ContDiffOn ℝ n (fun y => ∫ r in Icc 0 b, g (r,y)) S := by
  induction n with
  | zero =>
    intro W _ _ g h
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun _ hx => (intD hb hk hs hu h hx).continuousWithinAt
  | succ n ih =>
    intro W _ _ g h
    rw [Nat.cast_succ, contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hu]
    exact ⟨by simp, _, ih (pdSmooth hb hu h), fun _ hx => intD hb hk hs hu h hx⟩

end Analysis

open IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.MetricVariation
open SpatialTimeDerivative
open private chartSmooth pull from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SpatialTimeDerivative

variable {M : Manifold} {U : Set M} {b : ℝ} {F : ℝ → M → ℝ}

private abbrev Strip (U : Set M) (b : ℝ) (F : ℝ → M → ℝ) :=
  ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞
    (fun p : ℝ × M => F p.1 p.2) (Icc 0 b ×ˢ U)

private def avg (b : ℝ) (F : ℝ → M → ℝ) (x : M) :=
  (∫ r in Icc 0 b, F r x) * (2*b)⁻¹

-- Intersect a closed ball with the model range. At a boundary point the
-- interior still meets every ball, giving uniqueness of derivatives.
private lemma patch (ho : IsOpen U) {x : M} (hx : x ∈ U) :
    let e := extChartAt M.model x
    ∃ S : Set (Model M), IsCompact S ∧ Convex ℝ S ∧ UniqueDiffOn ℝ S ∧
      S ∈ 𝓝[range M.model] (e x) ∧ S ⊆ e.target ∩ e.symm ⁻¹' U := by
  let e := extChartAt M.model x
  have hx' : x ∈ e.source := mem_extChartAt_source x
  have ht : e.target ∈ 𝓝[range M.model] (e x) := extChartAt_target_mem_nhdsWithin x
  have hc : ContinuousWithinAt e.symm (range M.model) (e x) :=
    (continuousOn_extChartAt_symm x _ (e.map_source hx')).mono_of_mem_nhdsWithin ht
  have hv := inter_mem ht (hc (ho.mem_nhds (show e.symm (e x) ∈ U by rwa [e.left_inv hx'])))
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhdsWithin_iff.mp hv
  obtain ⟨a,ha,har⟩ := exists_between hr
  have he : e x ∈ range M.model := mem_range_self _
  refine ⟨Metric.closedBall (e x) a ∩ range M.model,
    (isCompact_closedBall _ _).inter_right M.model.isClosed_range,
    (convex_closedBall _ _).inter M.model.convex_range, ?_,
    inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds _ ha))
      self_mem_nhdsWithin, (fun z hz => hs ⟨Metric.closedBall_subset_ball har hz.1,hz.2⟩)⟩
  apply uniqueDiffOn_convex ((convex_closedBall _ _).inter M.model.convex_range)
  obtain ⟨y,hy,hd⟩ := Metric.mem_closure_iff.mp (M.model.range_subset_closure_interior he) a ha
  rw [interior_inter]
  exact ⟨y, interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
    (Metric.mem_ball.mpr (by rwa [dist_comm])), hy⟩

set_option maxHeartbeats 900000 in
private lemma averageAt (hb : 0 < b) (ho : IsOpen U) (hf : Strip U b F)
    {x : M} (hx : x ∈ U) :
    ContMDiffAt M.model 𝓘(ℝ, ℝ) ∞ (avg b F) x ∧
    ∀ v : Tangent M x, d (avg b F) x v =
      (∫ r in Icc 0 b, d (F r) x v) * (2*b)⁻¹ := by
  let e := extChartAt M.model x
  let G := pull F x
  obtain ⟨S,hk,hs,hu,hn,hsub⟩ := patch ho hx
  have hx' : e x ∈ S := mem_of_mem_nhdsWithin (show e x ∈ range M.model from mem_range_self _) hn
  have hg : ContDiffOn ℝ ∞ G (Icc 0 b ×ˢ S) := by
    rintro ⟨r,z⟩ ⟨hr,hz⟩
    have ht : z ∈ e.target := (hsub hz).1
    have H := chartSmooth (F := F) ho hf hr (show e.symm z ∈ U from (hsub hz).2)
      (e.map_target ht)
    change ContDiffWithinAt ℝ ∞ G (Icc 0 b ×ˢ range M.model) (r,e (e.symm z)) at H
    rw [e.right_inv ht] at H
    apply H.mono
    exact prod_mono Subset.rfl (fun z hz => by
      rw [← e.right_inv (hsub hz).1]; exact mem_range_self _)
  have he : ContMDiffAt M.model 𝓘(ℝ, Model M) ∞ e x :=
    contMDiffAt_extChartAt' (mem_chart_source _ _)
  have hinv : ∀ᶠ y in 𝓝 x, e.symm (e y) = y := by
    filter_upwards [(isOpen_extChartAt_source (I := M.model) x).mem_nhds
      (mem_extChartAt_source x)] with y hy using e.left_inv hy
  let A := fun z => (∫ r in Icc 0 b, G (r,z)) * (2*b)⁻¹
  have heq : avg b F =ᶠ[𝓝 x] A ∘ e := by
    filter_upwards [hinv] with y hy
    exact congrArg (avg b F) hy.symm
  have hm : MapsTo e univ (range M.model) := fun _ _ => mem_range_self _
  have hd := (he.mdifferentiableAt (by simp)).hasMFDerivAt.hasMFDerivWithinAt (s := univ)
  constructor
  · have hA : ContDiffOn ℝ ∞ A S :=
      (contDiffOn_infty.mpr (intSmooth hb hk hs hu · hg)).mul contDiffOn_const
    exact (((hA _ hx').mono_of_mem_nhdsWithin hn).contMDiffWithinAt.comp x
      he.contMDiffWithinAt hm).contMDiffAt univ_mem |>.congr_of_eventuallyEq heq
  intro v
  have hA := ((intD hb hk hs hu hg hx').mul_const (2*b)⁻¹).mono_of_mem_nhdsWithin hn
  have hA' := ((hA.hasMFDerivWithinAt.comp x hd hm).hasMFDerivAt univ_mem).congr_of_eventuallyEq heq
  let D := partialD S b G
  have eqr (r) (hr : r ∈ Icc 0 b) : d (F r) x v = D (r,e x) (components x x v) := by
    have hR : HasFDerivWithinAt (fun z => G (r,z)) (D (r,e x)) S (e x) :=
      (hg.differentiableOn (by simp) (r,e x) ⟨hr,hx'⟩).hasFDerivWithinAt.comp (e x)
        (((hasFDerivAt_const r (e x)).prodMk (hasFDerivAt_id (𝕜 := ℝ) (e x))).hasFDerivWithinAt)
        (fun _ hy => ⟨hr,hy⟩)
    have E : F r =ᶠ[𝓝 x] (fun z => G (r,z)) ∘ e :=
      hinv.mono fun _ hy => congrArg (F r) hy.symm
    unfold d
    rw [(((hR.mono_of_mem_nhdsWithin hn).hasMFDerivWithinAt.comp x hd hm).hasMFDerivAt
      univ_mem |>.congr_of_eventuallyEq E).mfderiv]
    rfl
  unfold d
  rw [hA'.mfderiv]
  change (2*b)⁻¹ * (∫ r in Icc 0 b, D (r,e x)) (components x x v) = _
  rw [ContinuousLinearMap.integral_apply (slice hx' (pdSmooth hb hu hg).continuousOn), mul_comm]
  exact congrArg (· * (2*b)⁻¹) (setIntegral_congr_fun measurableSet_Icc (fun r hr => (eqr r hr).symm))

open IndexGeometry.GEO12.TensorCalculus IndexGeometry.GEO12.Transport.Native

-- Metric compatibility gives the correction term for a nonparallel field.
private lemma hessLocal (g : RiemannianMetric M) (ho : IsOpen U)
    {f : M → ℝ} (hf : ScalarOn M U f) {X : TangentField M}
    (hX : VectorFieldOn M U X) {x : M} (hx : x ∈ U) :
    hess g f x (X x) (X x) = d (fun y => d f y (X y)) x (X x) -
      d f x (nabla g X X x) := by
  have dual (y : M) (v : Tangent M y) : g.g y v (gradient g f y) = d f y v :=
    metricDual M g y (mfderiv M.model 𝓘(ℝ, ℝ) f y).toLinearMap v
  have hg : VectorFieldOn M U (gradient g f) := by
    apply smooth_of_metric g ho
    intro B hB sub Z hZ
    exact (directional_smooth hB (hf.mono sub) hZ).congr (fun y _ => dual y (Z y))
  have H := compatible M g U ho X X (gradient g f) hX hX hg x hx
  simp only [dual] at H
  rw [g.symm x (X x) (nabla g X (gradient g f) x), add_comm] at H
  exact eq_sub_of_add_eq H.symm

private lemma intDirection (ho : IsOpen U) (hf : Strip U b F)
    {x : M} (hx : x ∈ U) (v : Tangent M x) :
    IntegrableOn (fun r => d (F r) x v) (Icc 0 b) := by
  let W := U ∩ (extChartAt M.model x).source
  have hw : IsOpen W := ho.inter (isOpen_extChartAt_source x)
  have hxw : x ∈ W := ⟨hx,mem_extChartAt_source x⟩
  have h := spatialSmooth (F := F) (X := extend x v) hw (convex_Icc _ _)
    (hf.mono (prod_mono Subset.rfl inter_subset_left)) ((extend_smooth x v).mono inter_subset_right)
  have hc := h.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
    (show MapsTo (fun r => (r,x)) (Icc 0 b) (Icc 0 b ×ˢ W) from fun _ hr => ⟨hr,hxw⟩)
  simpa only [Function.comp_def, id, extend_self] using hc.integrableOn_Icc (μ := volume)

set_option maxHeartbeats 800000 in
private lemma avgHess (g : RiemannianMetric M) (hb : 0 < b) (ho : IsOpen U)
    (hf : Strip U b F) {x : M} (hx : x ∈ U) {X : TangentField M}
    (hX : VectorFieldOn M U X) :
    IntegrableOn (fun r => hess g (F r) x (X x) (X x)) (Icc 0 b) ∧
    hess g (avg b F) x (X x) (X x) =
      (∫ r in Icc 0 b, hess g (F r) x (X x) (X x)) * (2*b)⁻¹ := by
  let H := fun r y => d (F r) y (X y)
  have hH : Strip U b H := spatialSmooth (F := F) ho (convex_Icc _ _) hf hX
  have hA : ScalarOn M U (avg b F) :=
    fun _ hy => (averageAt hb ho hf hy).1.contMDiffWithinAt
  have eq : (fun y => d (avg b F) y (X y)) =ᶠ[𝓝 x] avg b H :=
    (ho.eventually_mem hx).mono fun y hy => (averageAt hb ho hf hy).2 (X y)
  have hi := intDirection ho hH hx (X x)
  have hj := intDirection ho hf hx (nabla g X X x)
  have e : EqOn (fun r => hess g (F r) x (X x) (X x))
      (fun r => d (H r) x (X x) - d (F r) x (nabla g X X x)) (Icc 0 b) := by
    intro r hr
    have hs : ScalarOn M U (F r) :=
      hf.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ hy => ⟨hr,hy⟩)
    exact hessLocal g ho hs hX hx
  refine ⟨(hi.sub hj).congr_fun e.symm measurableSet_Icc, ?_⟩
  have de : d (fun y => d (avg b F) y (X y)) x (X x) = d (avg b H) x (X x) := by
    unfold d
    unfold d at eq
    rw [eq.mfderiv_eq]
    rfl
  rw [hessLocal g ho hA hX hx, de, (averageAt hb ho hH hx).2, (averageAt hb ho hf hx).2,
    setIntegral_congr_fun measurableSet_Icc e, integral_sub hi hj, sub_mul]

theorem integralSupport : Specs.IndexGeometry.GEO12.Support.LengthIntegral.integralSupport := by
  intro M g U b F m h
  let G := fun r y => F y r
  have hf : Strip U b G :=
    h.smooth.comp (contMDiffOn_snd.prodMk contMDiffOn_fst) (fun _ hp => ⟨hp.2,hp.1⟩)
  have e : (fun z => (∫ r in Icc 0 b, F z r) / (2*b)) = avg b G :=
    funext fun _ => div_eq_mul_inv _ _
  dsimp only
  rw [e]
  refine ⟨fun _ hx => (averageAt h.pos h.opened hf hx).1.contMDiffWithinAt, ?_⟩
  intro x hx v
  let W := U ∩ (extChartAt M.model x).source
  have hw : IsOpen W := h.opened.inter (isOpen_extChartAt_source x)
  have hh := avgHess g h.pos hw (F := G) (hf.mono (prod_mono Subset.rfl inter_subset_left))
    (x := x) ⟨hx,mem_extChartAt_source x⟩ (X := extend x v)
    ((extend_smooth x v).mono inter_subset_right)
  simp only [extend_self] at hh
  have hi := setIntegral_mono_on hh.1.norm (h.integrable.mul_const (g.g x v v))
    measurableSet_Icc (fun r hr => by rw [Real.norm_eq_abs]; exact h.bound x hx r hr v)
  have hb : 0 < 2*b := mul_pos two_pos h.pos
  rw [hh.2, abs_mul, abs_of_pos (inv_pos.mpr hb), div_eq_mul_inv, mul_right_comm
    (∫ r in Icc 0 b, m r) (2*b)⁻¹, ← Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_right _ (inv_pos.mpr hb).le
  rw [integral_mul_const] at hi
  exact (norm_integral_le_integral_norm _).trans hi

end IndexGeometry.GEO12.Support.LengthIntegral

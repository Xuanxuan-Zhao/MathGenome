import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.IndexPaths
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.MinimizingIndexForm
import Mathlib.Tactic.FinCases
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
noncomputable section
open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter
open IndexGeometry.GEO12 IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.ReducedLength
open SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.BundleOperationsData
open SmoothManifolds.TangentData (TangentSpace)
open P202.ConnectionData P202.LeviCivitaData
open P202.SecondVariationData P202.MinimizingIndexData
open P202.CurveData (PiecewiseC1Curve)
open IndexGeometry.GEO12.Atlas
set_option maxHeartbeats 1200000
namespace IndexGeometry.GEO12.IndexPaths
open P202.Geometry SmoothManifolds.TangentBundleData
set_option backward.isDefEq.respectTransparency false

private theorem extendC1 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hf : ContDiffWithinAt ℝ 1 f (Icc 0 1) t) :
    ∃ g, ContDiffAt ℝ 1 g t ∧ f =ᶠ[𝓝[Icc 0 1] t] g := by
  obtain ⟨u, hu, _, hd⟩ := hf.contDiffOn (m := 1) le_rfl (by simp)
  rw [insert_eq_of_mem ht] at hu
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hu
  let a := max 0 (t-δ/2)
  let b := min 1 (t+δ/2)
  have hab : a < b := by
    have := ht.1
    have := ht.2
    exact max_lt (lt_min zero_lt_one (by linarith)) (lt_min (by linarith) (by linarith))
  have h : ContDiffOn ℝ 1 f (Icc a b) := by
    apply hd.mono
    intro y hy
    obtain ⟨⟨h₁,h₂⟩, h₃,h₄⟩ : (0 ≤ y ∧ t-δ/2 ≤ y) ∧ y ≤ 1 ∧ y ≤ t+δ/2 :=
      ⟨max_le_iff.mp hy.1, le_min_iff.mp hy.2⟩
    exact hsub ⟨Metric.mem_ball.mpr (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith), h₁,h₃⟩
  let d := fun y => derivWithin f (Icc a b) (projIcc a b hab.le y)
  have dc : Continuous d := (h.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl).comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) (fun y => (projIcc a b hab.le y).property)
  let g := fun y => (∫ z in a..y, d z) + f a
  have dg (y : ℝ) : HasDerivAt g (d y) y :=
    (intervalIntegral.integral_hasDerivAt_right (dc.intervalIntegrable a y)
      dc.stronglyMeasurable.stronglyMeasurableAtFilter dc.continuousAt).add_const _
  refine ⟨g, (contDiff_one_iff_deriv.mpr ⟨fun y => (dg y).differentiableAt,
    (funext fun y => (dg y).deriv).symm ▸ dc⟩).contDiffAt, ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Ioo_mem_nhds (show t-δ/2 < t by linarith) (show t < t+δ/2 by linarith))] with y hy hyt
  have hay := max_le hy.1 hyt.1.le
  have hyb := le_min hy.2 hyt.2.le
  have de (z : ℝ) (hz : z ∈ Ioo a y) : HasDerivAt f (d z) z := by
    have hz' : z ∈ Ioo a b := ⟨hz.1, hz.2.trans_le hyb⟩
    have hm := Ioo_subset_Icc_self hz'
    unfold d
    rw [projIcc_of_mem hab.le hm]
    exact ((h.differentiableOn one_ne_zero z hm).hasDerivWithinAt).hasDerivAt
      (Icc_mem_nhds hz'.1 hz'.2)
  unfold g
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hay
    (h.continuousOn.mono (Icc_subset_Icc le_rfl hyb)) de (dc.intervalIntegrable a y), sub_add_cancel]

variable {N : Manifold} {S : SmoothManifold N.dim .euclidean N}
  {c : ℝ → N} {t : ℝ}

private theorem chartCriterion {n : ℕ∞ω} :
    ContMDiffWithinAt 𝓘(ℝ, ℝ) N.model n c Geometry.unitInterval t ↔
    ContinuousWithinAt c Geometry.unitInterval t ∧
    ContDiffWithinAt ℝ n (fun r => (chart N (c t) (c r)).val) Geometry.unitInterval t := by
  rw [contMDiffWithinAt_iff, extChartAt_model_space_eq_id]
  have he : (extChartAt N.model (c t) : N → Model N) =
      fun y => (chart N (c t) y).val := funext fun _ => N.inclusion _
  rw [he]
  simp [Function.comp_def]

private theorem competitor (h : IsSmoothMap N.presentation S id)
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) N.model 1 c Geometry.unitInterval) :
    P202.CurveData.CoordinateC1On S c Geometry.unitInterval := by
  apply PiecewiseCurves.CoordinateC1On.postcomp h hc.continuousOn
  intro r hr
  obtain ⟨g,hg,he⟩ := extendC1 hr (chartCriterion.mp (hc r hr)).2
  exact ⟨chart N (c r), N.compatible (chart_mem_atlas _ _), mem_chart_source _ _,
    g, hg, (he.self_of_nhdsWithin hr).symm, he⟩

private theorem smoothSegment (h : IsSmoothMap S N.presentation id)
    {C : Connection (tangentBundle S)} (hc : IsAffineGeodesicSegment C c 0 1) :
    ContMDiffOn 𝓘(ℝ, ℝ) N.model ∞ c Geometry.unitInterval := by
  intro r hr
  have hs : (0 : ℝ) ∈ Ioo (-1) 1 := ⟨neg_one_lt_zero,zero_lt_one⟩
  have hcc : ContinuousWithinAt c Geometry.unitInterval r :=
    FirstVariation.variation_continuousOn_slice hc.1 hs r hr
  refine chartCriterion.mpr ⟨hcc, ?_⟩
  obtain ⟨d,hd,hp,x,hx,hxt,heq⟩ := hc.1.2 (0,r) ⟨hs,hr⟩
  obtain ⟨U,ho,hu,F,hF,hrep⟩ := (h (c r)).2 d hd (chart N (c r))
    (N.compatible (chart_mem_atlas _ _)) hp (mem_chart_source _ _)
  have hi : Tendsto (fun y : ℝ => ((0:ℝ),y)) (𝓝[Icc 0 1] r)
      (𝓝[Ioo (-1) 1 ×ˢ Icc 0 1] (0,r)) :=
    ((continuous_const.prodMk continuous_id).continuousAt.continuousWithinAt).tendsto_nhdsWithin
      (fun _ hy => ⟨hs,hy⟩)
  have hu' : x (0,r) ∈ U := hxt.symm ▸ hu
  have H : ContDiffAt ℝ ∞ (fun y : ℝ => F (x (0,y))) r :=
    (hF.contDiffAt (ho.mem_nhds hu')).comp r (hx.comp r (contDiffAt_const.prodMk contDiffAt_id))
  apply H.contDiffWithinAt.congr_of_eventuallyEq_of_mem _ hr
  filter_upwards [heq.comp_tendsto hi, hrep.comp_tendsto hcc] with y hy hy'
  change (d (c y)).val = x (0,y) at hy
  rw [← hy]
  exact hy'.symm

variable (e : ∀ p, TangentSpace S p ≃ₗ[ℝ] TangentSpace N.presentation p)
  (h : IsSmoothMap S N.presentation id)
  (he : ∀ p, SmoothManifolds.DifferentialData.IsDifferential S N.presentation id p
    (e p).toLinearMap)
include h he in
private theorem compareVelocity (hc : ContMDiffOn 𝓘(ℝ, ℝ) N.model 1 c Geometry.unitInterval)
    (ht : t ∈ Geometry.unitInterval) {v : TangentSpace S (c t)}
    (hv : PiecewiseCurves.HasVelocityWithinAt S c Geometry.unitInterval t v) :
    (tangentEquiv N (c t)).symm (e (c t) v) = velocity c Geometry.unitInterval t := by
  obtain ⟨hcc,d,hd,hp,hdv⟩ := hv
  have hm := N.compatible (chart_mem_atlas _ (c t))
  obtain ⟨U,ho,hu,F,hF,hrep⟩ := (h (c t)).2 d hd (chart N (c t)) hm hp (mem_chart_source _ _)
  have hj := SmoothManifolds.differential_jacobian S N.presentation id h (c t) _ (he _)
    d (chart N (c t)) hd hm hp (mem_chart_source _ _)
    ((P202.MetricData.tangentStructure S).fiberCoordinates.equiv d hd (c t) hp) (coords N (c t))
    ((P202.MetricData.tangentStructure S).fiberCoordinates.isCoordinates d hd (c t) hp)
    ⟨SmoothManifolds.coordinateGerm _ _ _ hm (mem_chart_source _ _), fun _ => rfl, fun _ _ => rfl⟩
    U F ho hu hF hrep v
  have hd' : HasDerivWithinAt (extChartAt N.model (c t) ∘ c)
      (coords N (c t) (e (c t) v)) Geometry.unitInterval t := by
    erw [hj]
    apply ((hF.contDiffAt (ho.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivWithinAt t hdv
      |>.congr_of_eventuallyEq_of_mem _ ht
    filter_upwards [hrep.comp_tendsto hcc] with y hy
    exact (N.inclusion _).trans hy.symm
  have huq := uniqueDiffOn_Icc (zero_lt_one : (0:ℝ) < 1) t ht
  have he' : MDifferentiableAt N.model 𝓘(ℝ, Model N) (extChartAt N.model (c t)) (c t) :=
    mdifferentiableAt_extChartAt (mem_chart_source _ _)
  have hc' := mfderiv_comp_mfderivWithin t he' ((hc t ht).mdifferentiableWithinAt (by simp))
    huq.uniqueMDiffWithinAt
  rw [mfderivWithin_eq_fderivWithin, mfderiv_extChartAt_self] at hc'
  exact (hd'.derivWithin huq).symm.trans (congrArg (fun L => L (1 : ℝ)) hc')

variable {k : RiemannianMetric N} {m : P202.MetricData.RiemannianMetric S}
  (hm : ∀ p v w, P202.MetricData.pairing m p v w =
    k.g p ((tangentEquiv N p).symm (e p v)) ((tangentEquiv N p).symm (e p w)))

include h he hm in
private theorem compareLength (q : PiecewiseC1Curve S 0 1)
    (hq : ContMDiffOn 𝓘(ℝ, ℝ) N.model 1 q Geometry.unitInterval) :
    Geometry.length k q Geometry.unitInterval = ENNReal.ofReal (P202.CurveData.length m q) := by
  have hi := (PiecewiseCurves.speed_integrable m q).1
  unfold Geometry.length Geometry.unitInterval P202.CurveData.length
  rw [intervalIntegral.integral_of_le zero_le_one, ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall (fun _ => Real.sqrt_nonneg _)), ← restrict_Ioo_eq_restrict_Icc,
    ← restrict_Ioo_eq_restrict_Ioc]
  apply lintegral_congr_ae
  have hn : ∀ᵐ t ∂volume, t ∉ P202.CurveData.breakpoints q :=
    (P202.CurveData.breakpoints q).finite_toSet.countable.ae_notMem _
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hn] with r hr hn'
  have hr' := Ioo_subset_Icc_self hr
  obtain ⟨hc,d,hd,hp,hv⟩ := PiecewiseCurves.hasVelocityAt_off_breakpoints q hr' hn'
  have eq := compareVelocity e h he hq hr' (v := P202.CurveData.velocity S q r)
    ⟨hc.continuousWithinAt, d, hd, hp, hv.hasDerivWithinAt⟩
  simp only [P202.CurveData.speed, P202.MetricData.tangentNorm, hm, eq, Geometry.unitInterval]

private def singlePiece (h : IsSmoothMap N.presentation S id)
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) N.model 1 c Geometry.unitInterval) :
    PiecewiseC1Curve S 0 1 where
  ordered := zero_le_one
  toFun := c
  continuousOn := hc.continuousOn
  pieces := 1
  node := ![0,1]
  monotone_node := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  first_node := rfl
  last_node := rfl
  regular := by
    intro i
    fin_cases i
    exact competitor h hc

theorem paths : Specs.IndexGeometry.GEO12.IndexPaths.paths := by
  intro N k _ S m C e hf h he hm hC c hc hmin
  have hs := smoothSegment h hc
  have h1 := hs.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
  have hv (r : ℝ) (hr : r ∈ Geometry.unitInterval) :
      (tangentEquiv N (c r)).symm (e (c r) (segmentTangent S c 0 1 r)) =
        velocity c Geometry.unitInterval r :=
    compareVelocity e h he h1 hr (FirstVariation.segmentVelocity_spec hc.1 zero_lt_one hr)
  refine ⟨hs, ?_, hv⟩
  have hd : distance k (c 0) (c 1) = ENNReal.ofReal (P202.CurveData.length m c) := by
    unfold distance
    apply le_antisymm
    · exact iInf_le_of_le c.toFun (iInf_le_of_le h1 (iInf_le_of_le rfl
        (iInf_le_of_le rfl (compareLength e h he hm c h1).le)))
    · refine le_iInf fun q => le_iInf fun hq => le_iInf fun h0 => le_iInf fun h1' => ?_
      exact (ENNReal.ofReal_le_ofReal (hmin (singlePiece hf hq) h0 h1')).trans
        (compareLength e h he hm (singlePiece hf hq) hq).ge
  have hl : P202.CurveData.length m c =
      P202.MetricData.tangentNorm m (c 0) (segmentTangent S c 0 1 0) := by
    unfold P202.CurveData.length
    rw [intervalIntegral.integral_of_le zero_le_one, integral_congr_ae
      (MinimizingIndexForm.geodesic_speed_ae_constant m C hC zero_lt_one hc)]
    simp [Real.volume_real_Ioc_of_le zero_le_one]
  intro r hr
  rw [hd, hl, ENNReal.toReal_ofReal (SmoothMetrics.tangentNorm_nonneg m _ _),
    ← MinimizingIndexForm.segment_speed_constant m C hC zero_lt_one hc r hr,
    SmoothMetrics.tangentNorm_sq, hm, hv r hr] <;> rfl

end IndexGeometry.GEO12.IndexPaths

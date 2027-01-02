import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.MorseVolume
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.DirichletSpectrum
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Integration
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Set Filter SmoothManifolds
open scoped Manifold ContDiff ENNReal
namespace IndexGeometry.GEO12.Morse
open Geometry Sobolev WeakEmbedding
open P202.Geometry.RiemannianVolume
open private chartEmbedding chartWeight measure_chart_local chartEmbedding_measurableEmbedding from
  MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.RiemannianVolume
open private cb cbFrame getRatio sumVolume from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Integration

variable {M : Manifold}

def metricDensity (g : RiemannianMetric M) : PositiveDensity M where
  value := volumeDensity g
  positive x b := Real.sqrt_pos.2 (Dirichlet.gram_positive g x b).det_pos
  change x b c := by
    have h : (b.toMatrix c).transpose * gram g x b * b.toMatrix c = gram g x c := by
      have e (v : Frame M x) : gram g x v = LinearMap.BilinForm.toMatrix v (g.g x) := by
        ext i j
        exact (LinearMap.BilinForm.toMatrix_apply v (g.g x) i j).symm
      rw [e, e, LinearMap.BilinForm.toMatrix_mul_basis_toMatrix]
    unfold volumeDensity
    rw [← h, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      mul_right_comm, ← sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  smooth U ho b hb := by
    have h := Dirichlet.smooth_det (fun x => gram g x (b x)) (U := U)
      (fun i j => g.smooth U ho _ _ (hb i) (hb j))
    intro x hx
    exact (Real.contDiffAt_sqrt (Dirichlet.gram_positive g x (b x)).det_pos.ne').comp_contMDiffWithinAt (f := fun y => (gram g y (b y)).det)
      (h x hx)

theorem frame_eq (a x : M) (hx : x ∈ (chart a).source) :
    chartFrame a x = ⇑(coordinateFrame a x) := by
  funext i
  unfold chartFrame Geometry.extend
  have hi := isInvertible_mfderiv_extChartAt (I := M.model) (x := a) (y := x) hx
  apply hi.inverse_apply_eq.mpr
  change components a a _ = components a x _
  rw [Dirichlet.frame_image a x hx]
  unfold components
  rw [mfderiv_extChartAt_self]
  rfl

private theorem weighted_map {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {e : X → Y} (he : MeasurableEmbedding e) (μ : Measure X) (w : Y → ℝ≥0∞) :
    (μ.map e).withDensity w = (μ.withDensity (w ∘ e)).map e := by
  ext1 s hs
  rw [withDensity_apply _ hs, Measure.map_apply he.measurable hs,
    withDensity_apply _ (he.measurable hs), Measure.restrict_map he.measurable hs,
    he.lintegral_map]
  rfl

attribute [local instance] Morse.baseMeas
local instance borelM : BorelSpace M := ⟨rfl⟩

open Support.AtlasComparison
private theorem chart_map (μ : Measure M) (a : M) :
    (μ.restrict (chart a).source).map (chart a) =
      (μ.comap (Subtype.val : (Atlas.chart M a).source → M)).map
        (chartEmbedding (Atlas.chart M a)) := by
  let c := Atlas.chart M a
  have hs : (chart a).source = c.source := extChartAt_source _ _
  have hm := (continuousOn_extChartAt (I := M.model) a).aemeasurable
    (μ := μ) (isOpen_extChartAt_source a).measurableSet
  change AEMeasurable (chart a) (μ.restrict (chart a).source) at hm
  rw [hs, ← map_comap_subtype_coe c.open_source.measurableSet] at hm ⊢
  rw [hm.map_map_of_aemeasurable measurable_subtype_coe.aemeasurable]
  exact congrArg (fun e => Measure.map e (μ.comap (Subtype.val : c.source → M)))
    (funext fun p => extValue M a p.val)

private theorem emb_range (a : M) :
    range (chartEmbedding (Atlas.chart M a)) = (chart a).target := by
  have hs : (chart a).source = (Atlas.chart M a).source := extChartAt_source _ _
  ext z
  constructor
  · rintro ⟨p,rfl⟩
    rw [show chartEmbedding _ p = chart a p.val from (extValue M a p.val).symm]
    exact (chart a).map_source (hs.symm ▸ p.property)
  · intro hz
    have hx := (chart a).map_target hz
    rw [hs] at hx
    exact ⟨⟨_,hx⟩,(extValue M a _).symm.trans ((chart a).right_inv hz)⟩

private theorem weighted_subtype (μ : Measure M) (w : M → ℝ≥0∞)
    {s : Set M} (hs : MeasurableSet s) :
    (μ.withDensity w).comap (Subtype.val : s → M) =
      (μ.comap (Subtype.val : s → M)).withDensity (w ∘ Subtype.val) := by
  have h := MeasurableEmbedding.subtype_coe hs
  apply h.map_injective
  rw [← weighted_map h, map_comap_subtype_coe hs, map_comap_subtype_coe hs,
    restrict_withDensity hs]

open scoped CompactlySupported
open TangentBundleData

private theorem makeMeasure (d : PositiveDensity M)
    (G : P202.MetricData.RiemannianMetric M.presentation)
    (K : FiberCoordinates M.presentation) (u : C_c(M, ℝ))
    (hu : ∀ (a : M) (p : (Atlas.chart M a).source),
      rho d a p.val = u p.val * chartWeight G K (Atlas.chart M a)
        (M.compatible (chart_mem_atlas _ a)) p)
    (μ : Measure M) [μ.Regular]
    (he : ∀ f : C_c(M, ℝ), (∫ x, f x ∂μ) = P202.VolumeData.integral G f) :
    ∃ ν : DensityMeasure d, ν.μ = μ.withDensity (fun x => ENNReal.ofReal (u x)) := by
  refine ⟨⟨μ.withDensity (fun x => ENNReal.ofReal (u x)), ?_⟩, rfl⟩
  intro a
  let c := Atlas.chart M a
  have hc := M.compatible (chart_mem_atlas _ a)
  have emb := chartEmbedding_measurableEmbedding c
  have cw : Continuous (chartWeight G K c hc) := (density_properties G).2.2.1 K c hc
  rw [chart_map, weighted_subtype μ _ c.open_source.measurableSet,
    measure_chart_local G μ he K c hc, ← withDensity_mul _ (g := (fun x => ENNReal.ofReal (u x)) ∘ (Subtype.val : c.source → M)) cw.measurable.ennreal_ofReal
      (u.continuous.measurable.ennreal_ofReal.comp measurable_subtype_coe),
    ← emb_range, ← emb.map_comap, weighted_map emb]
  congr 2
  funext p
  have hx : p.val ∈ (chart a).source := by rw [chart, extChartAt_source]; exact p.property
  change ENNReal.ofReal (chartWeight G K c hc p) * ENNReal.ofReal (u p.val) =
    ENNReal.ofReal (rho d a ((chart a).symm (chartEmbedding c p)))
  have hw : 0 ≤ chartWeight G K c hc p := by
    unfold chartWeight
    rw [(density_coordinates G K c hc p).1]
    exact Real.sqrt_nonneg _
  rw [show chartEmbedding c p = chart a p.val from (extValue M a p.val).symm,
    (chart a).left_inv hx, hu a p, mul_comm (u p.val), ENNReal.ofReal_mul hw]

set_option maxHeartbeats 1200000 in
theorem volumeInput : VolumeInput := by
  intro S N _ g A P
  let d := metricDensity A.induced
  obtain ⟨G⟩ := P202.Geometry.SmoothMetrics.exists_metric S.presentation
  let K := (P202.MetricData.tangentStructure S.presentation).fiberCoordinates
  let one : C_c(S, ℝ) := ⟨⟨fun _ => 1, continuous_const⟩, HasCompactSupport.of_compactSpace _⟩
  obtain ⟨u,hu⟩ := getRatio d one K G
  have ratio (a : S) (p : (Atlas.chart S a).source) :
      rho d a p.val = u p.val * chartWeight G K (Atlas.chart S a)
        (S.compatible (chart_mem_atlas _ a)) p := by
    have hx : p.val ∈ (chart a).source := by rw [chart, extChartAt_source]; exact p.property
    rw [rho_eq_frame d a p.val hx]
    have eq := hu (Atlas.chart S a) (S.compatible (chart_mem_atlas _ a)) p
    rw [show one p.val = 1 from rfl, one_mul] at eq
    refine Eq.trans ?_ eq
    apply congrArg (d.value p.val)
    apply DFunLike.coe_injective
    rw [cbFrame K a p.val p.property, frame_eq a p.val hx]
  have pos (x : S) : 0 ≤ u x := by
    let p : (Atlas.chart S x).source := ⟨x,mem_chart_source _ _⟩
    have h := rho_positive d x x (mem_extChartAt_source x)
    rw [show rho d x x = _ from ratio x p] at h
    unfold chartWeight at h
    have hc := S.compatible (chart_mem_atlas _ x)
    rw [(density_coordinates G K _ hc p).1] at h
    exact (pos_of_mul_pos_left h (Real.sqrt_nonneg _)).le
  obtain ⟨μ,hr,_,he,_⟩ := measure_chart_exists G
  let : μ.Regular := hr
  obtain ⟨ν,hν⟩ := makeMeasure d G K u ratio μ he
  refine ⟨d,rfl,ν,?_⟩
  intro F hF
  let f : C_c(S, ℝ) := ⟨⟨fun x => u x * F x, u.continuous.mul hF⟩,
    HasCompactSupport.of_compactSpace _⟩
  rw [hν, integral_withDensity_eq_integral_toReal_smul (f := fun x => ENNReal.ofReal (u x)) u.continuous.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (pos _), smul_eq_mul]
  change Integration.chartSum P (fun a x => F x * Integration.weight A.induced a x) =
    ∫ x, f x ∂μ
  rw [he]
  symm
  apply sumVolume G K P f
  intro a x hx
  have hs : x ∈ (chart a).source := by rw [chart, extChartAt_source]; exact hx
  have hw : Integration.weight A.induced a x = rho d a x := by
    rw [rho_eq_frame d a x hs]
    unfold Integration.weight
    rw [frame_eq a x hs]
    rfl
  rw [hw, show rho d a x = _ from ratio a ⟨x,hx⟩]
  unfold chartWeight
  rw [(density_coordinates G K _ _ _).1]
  change F x * (u x * _) = u x * F x * _
  rw [← mul_assoc, mul_comm (F x)]

end IndexGeometry.GEO12.Morse

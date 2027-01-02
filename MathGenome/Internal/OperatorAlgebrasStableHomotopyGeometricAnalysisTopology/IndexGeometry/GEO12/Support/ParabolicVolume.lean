import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ParabolicVolume
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Integration
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Batteries.Tactic.OpenPrivate

noncomputable section
open scoped Manifold ContDiff CompactlySupported
open MeasureTheory Set SmoothManifolds
namespace IndexGeometry.GEO12.Parabolic.Reference
open Geometry Atlas Support.Integration P202.Geometry.RiemannianVolume
open private cb E compEq getRatio from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Integration
open private chartEmbedding chartWeight measure_chart_local chartEmbedding_measurableEmbedding from
  MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.RiemannianVolume
variable {M : Manifold}
set_option maxHeartbeats 1200000

private theorem gram_pos (g : RiemannianMetric M) (x : M) (b : Frame M x) :
    0 < (gram g x b).det :=
  (MetricVolumeResults.bilinear_gram_posDef (g.g x) (g.symm x) (g.positive x) b).det_pos

private def densityOf (g : RiemannianMetric M) : PositiveDensity M where
  value := volumeDensity g
  positive x b := Real.sqrt_pos.mpr (gram_pos g x b)
  change x b c := by
    have eq (z : Frame M x) : gram g x z = LinearMap.BilinForm.toMatrix z (g.g x) := by
      ext i j
      rw [LinearMap.BilinForm.toMatrix_apply]
      rfl
    have h : gram g x c = (b.toMatrix c).transpose * gram g x b * b.toMatrix c := by
      rw [eq, eq, LinearMap.BilinForm.toMatrix_mul_basis_toMatrix]
    unfold volumeDensity
    rw [h, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, mul_right_comm,
      ← sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  smooth U hu b hb := by
    have hs : ScalarOn M U (fun x => (gram g x (b x)).det) := by
      simp only [Matrix.det_apply']
      apply contMDiffOn_finsetSum
      intro σ _
      apply ContMDiffOn.mul contMDiffOn_const
      apply contMDiffOn_finsetProd
      intro i _
      exact g.smooth U hu _ _ (hb (σ i)) (hb i)
    intro x hx
    exact (Real.contDiffAt_sqrt (n := ∞) (gram_pos g x (b x)).ne').contMDiffAt.comp_contMDiffWithinAt
      x (hs x hx)

private theorem rho_chart (d : PositiveDensity M) (K : TangentBundleData.FiberCoordinates M.presentation)
    (a x : M) (hx : x ∈ (chart M a).source) :
    Sobolev.rho d a x = d.value x (cb K (chart M a) (M.compatible (chart_mem_atlas _ a)) x) := by
  let b := cb K (chart M a) (M.compatible (chart_mem_atlas _ a)) x
  let s := Pi.basisFun ℝ (Fin M.dim)
  have eq : b.toMatrix s = LinearMap.toMatrix s s (tangentCoordChange M.model x a x).toLinearMap := by
    ext i j
    simp only [b, cb, dite_eq_left hx, LinearMap.toMatrix_apply]
    have e := compEq K a x hx (s j)
    unfold components mfderiv at e
    rw [ite_eq_left (mdifferentiableAt_extChartAt (I := M.model) (x := a) hx)] at e
    exact congrArg (fun v => s.repr v i) e.symm
  have he := d.change x b s
  erw [eq, LinearMap.det_toMatrix] at he
  have hp := d.positive x s
  erw [he] at hp
  unfold Sobolev.rho
  erw [he, mul_comm, mul_div_cancel_right₀ _ (left_ne_zero_of_mul hp.ne')]

open scoped ENNReal
private theorem weighted_map {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    {f : A → B} (hf : MeasurableEmbedding f) (μ : Measure A) (w : B → ℝ≥0∞) :
    (μ.withDensity (w ∘ f)).map f = (μ.map f).withDensity w := by
  ext1 s hs
  rw [hf.map_apply, withDensity_apply _ (hf.measurable hs), withDensity_apply _ hs,
    hf.restrict_map, hf.lintegral_map]
  rfl


private theorem densityMeasure (h : Closed M) (d : PositiveDensity M) :
    Nonempty (Sobolev.DensityMeasure d) := by
  let : CompactSpace M := h.1
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let K := (P202.MetricData.tangentStructure M.presentation).fiberCoordinates
  obtain ⟨G⟩ := P202.Geometry.SmoothMetrics.exists_metric M.presentation
  let one : C_c(M, ℝ) := ⟨⟨fun _ => 1, continuous_const⟩, HasCompactSupport.of_compactSpace _⟩
  obtain ⟨u, hu⟩ := getRatio d one K G
  obtain ⟨μ, hr, _, he, _⟩ := measure_chart_exists G
  let : μ.Regular := hr
  let w := fun x : M => ENNReal.ofReal (u x)
  refine ⟨⟨μ.withDensity w, ?_⟩⟩
  intro a
  let c := chart M a
  let e := extChartAt M.model a
  have hc := M.compatible (chart_mem_atlas _ a)
  let j := chartEmbedding c
  have hj : MeasurableEmbedding j := chartEmbedding_measurableEmbedding c
  have je (p : c.source) : j p = e p.val := (Support.AtlasComparison.extValue M a p.val).symm
  have hs : e.source = c.source := extChartAt_source ..
  have htarget : range j = e.target := by
    ext y
    constructor
    · rintro ⟨p,rfl⟩
      rw [je]
      exact e.map_source (hs.symm ▸ p.property)
    · intro hy
      have hx := e.map_target hy
      rw [hs] at hx
      exact ⟨⟨_,hx⟩, (je ⟨_,hx⟩).trans (e.right_inv hy)⟩
  let r := fun y => ENNReal.ofReal (Sobolev.rho d a (e.symm y))
  let v := fun p : c.source => ENNReal.ofReal (chartWeight G K c hc p)
  have hv : Continuous (chartWeight G K c hc) := (density_properties G).2.2.1 K c hc
  have factor : v * (w ∘ Subtype.val) = r ∘ j := by
    funext p
    have hp : p.val ∈ e.source := by rw [hs]; exact p.property
    have hq : 1 * d.value p.val (cb K c hc p.val) = u p.val * chartWeight G K c hc p :=
      hu c hc p
    have pos : 0 < chartWeight G K c hc p := by
      unfold chartWeight
      rw [(density_coordinates G K c hc p).1]
      exact (density_coordinates G K c hc p).2
    rw [one_mul] at hq
    simp only [Pi.mul_apply, Function.comp_apply, v, w, r, je, e.left_inv hp,
      rho_chart d K a p.val p.property]
    erw [hq, mul_comm (u p.val), ENNReal.ofReal_mul pos.le]
  change Measure.map e ((μ.withDensity w).restrict e.source) =
    (volume.restrict e.target).withDensity r
  have hm : AEMeasurable e ((μ.withDensity w).restrict c.source) := by
    rw [← hs]
    exact (continuousOn_extChartAt (I := M.model) a).aemeasurable (isOpen_extChartAt_source a).measurableSet
  have hi := MeasurableEmbedding.subtype_coe c.open_source.measurableSet
  rw [hs, restrict_withDensity c.open_source.measurableSet,
    ← map_comap_subtype_coe c.open_source.measurableSet, ← weighted_map hi]
  rw [AEMeasurable.map_map_of_aemeasurable _ hi.measurable.aemeasurable]
  · rw [show e ∘ (Subtype.val : c.source → M) = j from funext fun p => (je p).symm,
      measure_chart_local G μ he K c hc]
    change Measure.map j (((volume.comap j).withDensity v).withDensity (w ∘ Subtype.val)) = _
    rw [← withDensity_mul (f := v) (g := w ∘ Subtype.val) _ hv.measurable.ennreal_ofReal
      (u.continuous.measurable.ennreal_ofReal.comp measurable_subtype_coe),
      factor, weighted_map hj, hj.map_comap, htarget]
  · rw [weighted_map hi, map_comap_subtype_coe c.open_source.measurableSet,
      ← restrict_withDensity c.open_source.measurableSet]
    exact hm

theorem volume_exists {M : Manifold} (h : Closed M) (_hdim : 0 < M.dim)
    (g : RiemannianMetric M) : Nonempty (Heat.Volume g) := by
  obtain ⟨ν⟩ := densityMeasure h (densityOf g)
  exact ⟨⟨densityOf g, rfl, ν⟩⟩

example : Specs.IndexGeometry.GEO12.Parabolic.Reference.volume_exists := @volume_exists

end IndexGeometry.GEO12.Parabolic.Reference

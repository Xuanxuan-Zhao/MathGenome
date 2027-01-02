import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ASDVolume
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MetricTransport
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Integration
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SobolevScaleCore
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
open scoped Manifold ContDiff CompactlySupported Classical Matrix ENNReal
open Set MeasureTheory Filter
namespace IndexGeometry.GEO12.ASD
open Geometry Sobolev.Scale
variable {M : Manifold}
set_option maxHeartbeats 1200000

private def density (g : RiemannianMetric M) : PositiveDensity M where
  value := volumeDensity g
  positive x b := Real.sqrt_pos.mpr (Transport.Native.gramPositive g x b).det_pos
  change x b c := by
    have eq (d : Frame M x) : gram g x d = LinearMap.BilinForm.toMatrix d (g.g x) := by
      ext i j
      simp [gram, LinearMap.BilinForm.toMatrix_apply]
    have h : (b.toMatrix c)ᵀ * gram g x b * b.toMatrix c = gram g x c := by
      rw [eq, eq]
      exact LinearMap.BilinForm.toMatrix_mul_basis_toMatrix b c (g.g x)
    unfold volumeDensity
    rw [← h, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      mul_right_comm, ← sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  smooth U ho b hb := by
    intro x hx
    have hd : ContMDiffWithinAt M.model 𝓘(ℝ, ℝ) ∞ (fun y => (gram g y (b y)).det) U x := by
      simp only [Matrix.det_apply']
      apply ContMDiffWithinAt.sum
      intro σ _
      apply ContMDiffWithinAt.mul contMDiffWithinAt_const
      apply ContMDiffWithinAt.prod
      intro i _
      exact g.smooth U ho _ _ (hb (σ i)) (hb i) x hx
    exact (Real.contDiffAt_sqrt (Transport.Native.gramPositive g x (b x)).det_pos.ne'
      (n := ∞)).contMDiffAt.comp_contMDiffWithinAt x hd

local instance baseMeas (M : Manifold) : MeasurableSpace M := borel M
local instance baseBorel (M : Manifold) : BorelSpace M := ⟨rfl⟩

private theorem partition (hm : Closed M) : Nonempty (ChartPartition M) := by
  let := hm.1
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover (fun a : M => chartDomain a)
    (fun a => isOpen_extChartAt_source a)
    (fun x _ => mem_iUnion.mpr ⟨x, mem_extChartAt_source x⟩)
  let I := {i : ℕ | i < S.card}
  let a := fun i : I => (S.equivFin.symm ⟨i.val,i.property⟩).val
  let U := fun i : I => chartDomain (a i)
  let D := fun i : I => U i \ ⋃ j : I, ⋃ (_ : j < i), U j
  have meas (i : I) : MeasurableSet (U i) := (isOpen_extChartAt_source _).measurableSet
  refine ⟨⟨I,a,D,fun i => (meas i).diff (MeasurableSet.iUnion fun j =>
    MeasurableSet.iUnion fun _ => meas j),fun _ _ h => h.1,?_,?_⟩⟩
  · have aux {i j : I} (h : i < j) : Disjoint (D i) (D j) :=
      disjoint_left.mpr fun _ hi hj => hj.2 (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨h,hi.1⟩⟩)
    exact fun _ _ h => (lt_or_gt_of_ne h).elim aux (fun h => (aux h).symm)
  · apply eq_univ_of_forall
    intro x
    have ex : ∃ i : I, x ∈ U i := by
      obtain ⟨y,hy⟩ := mem_iUnion.mp (hS (mem_univ x))
      obtain ⟨h,hy⟩ := mem_iUnion.mp hy
      let k := S.equivFin ⟨y,h⟩
      exact ⟨⟨k.val,k.isLt⟩,by simpa [U,a,k] using hy⟩
    obtain ⟨i,hi,hmin⟩ := wellFounded_lt.has_min {i : I | x ∈ U i} ex
    refine mem_iUnion.mpr ⟨i,hi,?_⟩
    simp only [mem_iUnion]
    exact fun ⟨j,h,hj⟩ => hmin j hj h

private theorem frame {a x : M} (hx : x ∈ chartDomain a) (i : Fin M.dim) :
    chartBasis a x i = chartFrame a x i := by
  have h : x ∈ (tangentTriv a).baseSet := by rw [tangentBase]; exact hx
  have hc := hx
  rw [chartDomain, extChartAt_source] at hc
  have he := TangentBundle.continuousLinearMapAt_trivializationAt_eq_core (I := M.model) hc
  let v := chartBasis a x i
  have hv : tangentCoordChange M.model x a x v = stdBasis M i := by
    have eq := DFunLike.congr_fun he v
    erw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem _ _ h] at eq
    refine eq.symm.trans ?_
    unfold v chartBasis
    erw [dite_eq_left h, Module.Basis.map_apply]
    exact (tangentTriv a).continuousLinearEquivAt ℝ x h |>.apply_symm_apply (stdBasis M i)
  unfold chartFrame Geometry.extend components
  symm
  apply (isInvertible_mfderiv_extChartAt hx).inverse_apply_eq.mpr
  rw [mfderiv_extChartAt_self, mfderiv, ite_eq_left (mdifferentiableAt_extChartAt hc)]
  exact hv.symm


private theorem rho_eq (d : PositiveDensity M) (a x : M) (hx : x ∈ chartDomain a) :
    Sobolev.rho d a x = d.value x (chartBasis a x) := by
  rw [rho_adapted d a hx]
  rfl

private theorem pushWeight {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    {e : A → B} (he : MeasurableEmbedding e) (μ : Measure B)
    (u : A → ℝ≥0∞) (v : B → ℝ≥0∞) (h : ∀ p, v (e p) = u p) :
    ((μ.comap e).withDensity u).map e = (μ.restrict (range e)).withDensity v := by
  ext1 s hs
  rw [Measure.map_apply he.measurable hs, withDensity_apply _ (he.measurable hs),
    withDensity_apply _ hs, ← he.map_comap, ← lintegral_indicator hs, he.lintegral_map,
    ← lintegral_indicator (he.measurable hs)]
  apply lintegral_congr
  intro p
  simp only [indicator, mem_preimage, h]

open P202.Geometry.RiemannianVolume
open private chartEmbedding chartWeight measure_chart_local chartEmbedding_measurableEmbedding
  chartWeight_continuous chartWeight_nonneg from
  MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.RiemannianVolume

private theorem localData (g : RiemannianMetric M) (μ : Measure M) [μ.Regular]
    (he : ∀ f : C_c(M, ℝ), (∫ p, f p ∂μ) = P202.VolumeData.integral (Transport.metric g) f)
    (a : M) :
    (Measure.map (Sobolev.chart a) (μ.restrict (chartDomain a)) =
      (volume.restrict (Sobolev.chart a).target).withDensity
        (fun y => ENNReal.ofReal (Sobolev.rho (density g) a ((Sobolev.chart a).symm y)))) ∧
    ∀ {K : Type} [RCLike K] (f : M → K), Integrable f μ → tsupport f ⊆ chartDomain a →
      IntegrableOn (fun y => (density g).value ((Sobolev.chart a).symm y)
        (chartBasis a ((Sobolev.chart a).symm y)) • f ((Sobolev.chart a).symm y))
        (Sobolev.chart a).target ∧ chartIntegral (density g) a f = ∫ x, f x ∂μ := by
  let G := Transport.metric g
  let L := (P202.MetricData.tangentStructure M.presentation).fiberCoordinates
  let c := Atlas.chart M a
  let e := Sobolev.chart a
  have hc := M.compatible (chart_mem_atlas _ a)
  have emb := chartEmbedding_measurableEmbedding c
  have src : chartDomain a = c.source := extChartAt_source M.model a
  have ep (p : c.source) : chartEmbedding c p = e p.val :=
    (Support.AtlasComparison.extValue M a p.val).symm
  have hp (p : c.source) : p.val ∈ chartDomain a := src.symm ▸ p.property
  have inv (p : c.source) : e.symm (chartEmbedding c p) = p.val := by
    rw [ep, e.left_inv (hp p)]
  have tgt : (Sobolev.chart a).target = range (chartEmbedding c) := by
    ext y
    constructor
    · intro hy
      exact ⟨⟨e.symm y, src ▸ e.map_target hy⟩,(ep _).trans (e.right_inv hy)⟩
    · rintro ⟨p,rfl⟩
      rw [ep]
      exact e.map_source (hp p)
  have wt (p : c.source) : (density g).value p.val (chartBasis a p.val) =
      chartWeight G L c hc p := by
    rw [chartWeight, (density_coordinates G L c hc p).1]
    change Real.sqrt (gram g p.val (chartBasis a p.val)).det = _
    congr 2
    ext i j
    simp only [gram, Matrix.of_apply, frame (hp p), P202.VolumeData.gramMatrix]
    erw [Support.Integration.frameCoords L a p.val p.property i,
      Support.Integration.frameCoords L a p.val p.property j]
    exact (Transport.pairing_eq g _ _ _).symm
  constructor
  · have hm : AEMeasurable e (μ.restrict (chartDomain a)) :=
      (continuousOn_extChartAt a).aemeasurable (isOpen_extChartAt_source a).measurableSet
    rw [src, ← map_comap_subtype_coe c.open_source.measurableSet] at hm ⊢
    rw [hm.map_map_of_aemeasurable measurable_subtype_coe.aemeasurable,
      show e ∘ (Subtype.val : c.source → M) = chartEmbedding c from funext fun p => (ep p).symm,
      measure_chart_local G μ he L c hc, tgt]
    apply pushWeight emb
    intro p
    change ENNReal.ofReal (Sobolev.rho (density g) a (e.symm (chartEmbedding c p))) = _
    rw [inv, rho_eq _ _ _ (hp p), wt]
  intro K _ f hf hs
  have cw := (chartWeight_continuous G L c hc).measurable.ennreal_ofReal
  have fin : ∀ᵐ p ∂volume.comap (chartEmbedding c), ENNReal.ofReal (chartWeight G L c hc p) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have eq (p : c.source) :
      (density g).value (e.symm (chartEmbedding c p)) (chartBasis a (e.symm (chartEmbedding c p))) •
        f (e.symm (chartEmbedding c p)) =
      (ENNReal.ofReal (chartWeight G L c hc p)).toReal • f p.val := by
    rw [inv, wt, ENNReal.toReal_ofReal (chartWeight_nonneg G L c hc p)]
  have sub := MeasurableEmbedding.subtype_coe c.open_source.measurableSet
  constructor
  · have h := hf.integrableOn (s := c.source)
    rw [IntegrableOn, ← map_comap_subtype_coe c.open_source.measurableSet,
      sub.integrable_map_iff, measure_chart_local G μ he L c hc,
      integrable_withDensity_iff_integrable_smul' cw fin] at h
    rw [IntegrableOn, tgt, ← emb.map_comap, emb.integrable_map_iff]
    exact h.congr (Eventually.of_forall fun p => (eq p).symm)
  · have hz : ∀ x ∉ c.source, f x = 0 := by
      intro x hx
      by_contra hn
      exact hx (src ▸ hs (subset_closure (show x ∈ Function.support f from hn)))
    unfold chartIntegral
    dsimp only
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
      ← map_comap_subtype_coe c.open_source.measurableSet, sub.integral_map,
      measure_chart_local G μ he L c hc, integral_withDensity_eq_integral_toReal_smul cw fin,
      tgt, ← emb.map_comap, emb.integral_map]
    exact integral_congr_ae (Eventually.of_forall eq)

theorem volumeData : Specs.IndexGeometry.GEO12.ASD.volumeData := by
  intro M hm g
  let := hm.1
  obtain ⟨R⟩ := partition hm
  obtain ⟨μ, hr, hfin, he, _⟩ := measure_chart_exists (Transport.metric g)
  let : μ.Regular := hr
  let : IsFiniteMeasureOnCompacts μ := ⟨hfin⟩
  have int {K : Type} [RCLike K] {f : M → K} (hf : Continuous f) : Integrable f μ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have realEq (f : M → ℝ) (hf : Continuous f) :
      Gauge.integral g R f = ∫ x, f x ∂μ := by
    let u : C_c(M, ℝ) := ⟨⟨f,hf⟩,HasCompactSupport.of_compactSpace f⟩
    exact ((he u).trans (Support.Integration.volumeComparison M g (Transport.metric g)
      (Transport.pairing_eq g) R u)).symm
  refine ⟨density g, ⟨μ,fun a => (localData g μ he a).1⟩, R, fun _ _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro a f hf hs
    rw [realEq f hf]
    exact (localData g μ he a).2 f (int hf) hs
  · intro a f hf hs
    obtain ⟨hi,eq⟩ := (localData g μ he a).2 f (int hf) hs
    refine ⟨hi,?_⟩
    have re : (∫ x, (f x).re ∂μ) = (∫ x, f x ∂μ).re := integral_re (int hf)
    have im : (∫ x, (f x).im ∂μ) = (∫ x, f x ∂μ).im := integral_im (int hf)
    rw [eq, realEq (fun x => (f x).re) (Complex.continuous_re.comp hf),
      realEq (fun x => (f x).im) (Complex.continuous_im.comp hf), re, im, mul_comm Complex.I, Complex.re_add_im]
  · intro f h hf hh
    rw [realEq (fun x => f x + h x) (hf.add hh), realEq _ hf, realEq _ hh, integral_add (int hf) (int hh)]
  · intro c f hf
    rw [realEq (fun x => c * f x) (continuous_const.mul hf), realEq _ hf, integral_const_mul]

end IndexGeometry.GEO12.ASD

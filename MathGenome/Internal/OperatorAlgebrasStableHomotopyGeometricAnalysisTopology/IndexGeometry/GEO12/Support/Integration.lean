import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Integration
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.AtlasComparison
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Integration.DensityIntegral
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Integration.Stokes
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.DivergenceGreen
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.LeviCivita

noncomputable section
open scoped Manifold ContDiff Topology
open Filter Set SmoothManifolds
open P202.ConnectionData P202.GreenData
namespace IndexGeometry.GEO12.Support.Integration
open IndexGeometry.GEO12.Atlas IndexGeometry.GEO12.Integration
open P202.Geometry.DivergenceGreen

theorem density : Specs.IndexGeometry.GEO12.Integration.density :=
  ⟨DensityIntegralResults.integral_exists_unique, DensityIntegralResults.finite_localization,
    DensityIntegralResults.locally_finite_localization, DensityIntegralResults.diffeomorphism⟩

theorem stokes : Specs.IndexGeometry.GEO12.Integration.stokes :=
  ⟨GlobalIntegrationResults.exists_integral, GlobalIntegrationResults.substitution,
    StokesResults.stokes, StokesResults.compact_support, StokesResults.empty_boundary_integral⟩

theorem green : Specs.IndexGeometry.GEO12.Integration.green :=
  ⟨P202.Geometry.LeviCivita.exists_unique, boundary_geometry_exists, divergence_theorem,
    divergence_compact, divergence_boundaryless, green_first, green_second,
    green_first_boundaryless, oriented_stokes⟩

set_option maxHeartbeats 800000 in
theorem derivative : Specs.IndexGeometry.GEO12.Integration.derivative := by
  intro M f hf x v
  have ha := (AtlasComparison.scalars M univ isOpen_univ f).mp hf x (mem_univ x)
  have hm := M.compatible (chart_mem_atlas _ x)
  obtain ⟨_, hd⟩ := (scalarContDiffAt_iff _ _ _ _).mp ha
  obtain ⟨U, ho, hx, H, hH, he⟩ := hd (chart M x) hm (mem_chart_source _ _)
  have hg : TangentData.GermChartExtension M.presentation x (chart M x)
      (scalarGerm M.presentation f x) H := by
    refine ⟨⟨U, ho, hx, hH⟩, ?_⟩
    unfold scalarGerm
    rw [dite_eq_left ha]
    exact Germ.coe_eq.mpr he
  have jac := derivation_coordinate_formula M.presentation x (chart M x) hm
    (mem_chart_source _ _) (tangentEquiv M x v) _ H hg
  refine jac.trans ?_
  change (∑ i, coords M x (tangentEquiv M x v) i *
    fderiv ℝ H (chart M x x).val (Pi.single i 1)) = _
  change (chart M x x).val ∈ U at hx
  rw [← AtlasComparison.extValue] at hx ⊢
  have ge : writtenInExtChartAt M.model 𝓘(ℝ, ℝ) x f =ᶠ[𝓝[range M.model]
      extChartAt M.model x x] H := by
    rw [← map_extChartAt_nhds]
    apply eventually_map.mpr
    filter_upwards [he, extChartAt_source_mem_nhds (I := M.model) x] with y hy hs
    change f ((extChartAt M.model x).symm (extChartAt M.model x y)) = H (extChartAt M.model x y)
    rw [(extChartAt M.model x).left_inv hs, AtlasComparison.extValue, hy]
  have der := ((hH.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have eq := (der.hasFDerivWithinAt.congr_of_eventuallyEq ge
    (ge.self_of_nhdsWithin (mem_range_self _))).fderivWithin M.model.uniqueDiffWithinAt_image
  have md := (contMDiffOn_univ.mp hf x).mdifferentiableAt (by simp)
  simp only [Geometry.d, tangentEquiv, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    mfderiv, ite_eq_left md, eq]
  let w := tangentSpaceCastModel M.model x v
  have hw : (∑ i, w i • (Pi.single i 1 : Geometry.Model M)) = w := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have h := congrArg (fderiv ℝ H (extChartAt M.model x x)) hw
  simp only [map_sum, map_smul, smul_eq_mul] at h
  exact h

set_option maxHeartbeats 800000 in
theorem covariant : Specs.IndexGeometry.GEO12.Integration.covariant := by
  intro M g C hc X K _ E D h hd s t L hs
  have hf : ScalarOn M univ (coefficient h s t L) :=
    L.contMDiff.comp_contMDiffOn (h.smooth univ isOpen_univ _ _ s.property t.property)
  let f : TangentData.GlobalSmooth M.presentation :=
    ⟨coefficient h s t L, (mem_globalSmoothAlgebra_iff M.presentation _).mpr
      fun x => (AtlasComparison.scalars M univ isOpen_univ _).mp hf x (mem_univ x)⟩
  have compact : IsCompact (ModelData.sectionSupport (mulSection f X).val) := by
    rcases hs with inst | hX
    · exact isClosed_closure.isCompact
    · exact hX
  have prod (x : M) : P202.ScalarData.divergence C (mulSection f X) x =
      parts C X D h s t L x := by
    rw [divergence_product_apply]
    have d := derivative M _ hf x ((tangentEquiv M x).symm (X.val x))
    rw [LinearEquiv.apply_symm_apply] at d
    exact congrArg (· + f.val x * P202.ScalarData.divergence C X x)
      (d.trans (hd s t L x _))
  constructor
  · intro b
    obtain ⟨F, Q, hF, hQ, he⟩ := divergence_theorem g C hc b (mulSection f X) compact
    refine ⟨F, Q, fun p => (hF p).trans (prod p), fun p => ?_, he⟩
    rw [hQ, flux_product]
  · intro hb
    obtain ⟨F, hF, he⟩ := divergence_boundaryless g C hc hb (mulSection f X) compact
    exact ⟨F, fun p => (hF p).trans (prod p), he⟩

/-- The boundary in the flux theorem is exactly the boundary used in Closed. -/
theorem boundary_eq (M : Manifold) :
    intrinsicBoundary M.presentation = M.model.boundary M := by
  ext x
  rw [intrinsicBoundary_iff_chart M.presentation (chart M x)
    (M.compatible (chart_mem_atlas _ x)) x (mem_chart_source _ _),
    mem_modelFace_iff_not_mem_interior]
  refine Iff.trans ?_ (M.model.isBoundaryPoint_iff_not_isInteriorPoint x).symm
  change _ ↔ extChartAt M.model x x ∉ interior (range M.model)
  rw [AtlasComparison.modelRange, AtlasComparison.extValue]

theorem covariant_closed {M : Manifold} (hm : Closed M)
    (g : P202.MetricData.RiemannianMetric M.presentation)
    (C : Connection (tangentBundle M.presentation)) (hc : P202.LeviCivitaData.IsLeviCivita g C)
    (X : Field M.presentation) {K : Type} [RCLike K] {E : SmoothBundle M K}
    (D : E.Connection) (h : E.Metric) (hd : Compatible D h)
    (s t : E.Section) (L : K →L[ℝ] ℝ) :
    IntegralZero g (parts C X D h s t L) :=
  (covariant M g C hc X K E D h hd s t L (.inl hm.1)).2 ((boundary_eq M).trans hm.2)

end IndexGeometry.GEO12.Support.Integration

namespace IndexGeometry.GEO12.Support.Integration
open IndexGeometry.GEO12.Atlas IndexGeometry.GEO12.Integration Geometry
open scoped CompactlySupported Classical
open MeasureTheory TangentBundleData MetricVolumeData FormPullbackData
open DensityIntegrationData LocalIntegrationData
set_option maxHeartbeats 1200000
variable {M : Manifold}

private theorem contract (g : RiemannianMetric M) (x : M) (v : Tangent M x)
    (i : Fin M.dim) :
    (∑ j, (gram g x (basis x))⁻¹ i j * g.g x v (basis x j)) = (basis x).repr v i := by
  let b := basis x
  let A := gram g x b
  have hp : A.PosDef := MetricVolumeResults.bilinear_gram_posDef (g.g x)
    (g.symm x) (g.positive x) b
  have h := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hp.det_pos.ne')
  have eq (j) : g.g x v (b j) = (A.mulVec (b.equivFun v)) j := by
    rw [g.symm]
    conv_lhs => rhs; rw [← b.sum_repr v]
    simp only [map_sum, map_smul, smul_eq_mul, Matrix.mulVec, dotProduct, A, gram,
      Matrix.of_apply, Module.Basis.equivFun_apply, mul_comm]
  change (∑ j, A⁻¹ i j * g.g x v (b j)) = _
  simp_rw [eq]
  change ((A⁻¹).mulVec (A.mulVec (b.equivFun v))) i = _
  rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
  rfl

theorem divergenceComparison : Specs.IndexGeometry.GEO12.Integration.divergenceComparison := by
  intro M g G _ C X Y h x
  let b := (basis x).map (tangentEquiv M x)
  unfold P202.ScalarData.divergence Geometry.divergence traceMetric
  rw [LinearMap.trace_eq_matrix_trace ℝ b]
  apply Finset.sum_congr rfl
  intro i _
  rw [contract]
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  change b.repr (pointDerivative C X.val x (b i)) i = _
  simp only [b, Module.Basis.map_apply, h, Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]

theorem frameCoords (K : FiberCoordinates M.presentation) (a x : M)
    (hx : x ∈ (chart M a).source) (i : Fin M.dim) :
    (K.equiv (chart M a) (M.compatible (chart_mem_atlas _ a)) x hx).symm
      ((Pi.basisFun ℝ (Fin M.dim)) i) = tangentEquiv M x (chartFrame a x i) := by
  have hm := M.compatible (chart_mem_atlas _ x)
  have hn := M.compatible (chart_mem_atlas _ a)
  have h := (AtlasComparison.maps M M id).mp contMDiff_id
  obtain ⟨U, ho, hu, H, hd, he⟩ := (h x).2 (chart M x) hm (chart M a) hn
    (mem_chart_source _ _) hx
  let v := chartFrame a x i
  have jac := differential_jacobian M.presentation M.presentation id h x _
    (differential_id _ x) (chart M x) (chart M a) hm hn (mem_chart_source _ _) hx
    (coords M x) (K.equiv _ hn x hx)
    ⟨coordinateGerm _ _ _ hm (mem_chart_source _ _), fun _ => rfl, fun _ _ => rfl⟩
    (K.isCoordinates _ hn x hx) U H ho hu hd he (tangentEquiv M x v)
  change (chart M x x).val ∈ U at hu
  rw [← AtlasComparison.extValue] at hu jac
  have ge : writtenInExtChartAt M.model 𝓘(ℝ, Model M) x (extChartAt M.model a)
      =ᶠ[𝓝[range M.model] extChartAt M.model x x] H := by
    rw [← map_extChartAt_nhds]
    apply eventually_map.mpr
    filter_upwards [he, extChartAt_source_mem_nhds (I := M.model) x] with y hy hs
    change extChartAt M.model a ((extChartAt M.model x).symm (extChartAt M.model x y)) = _
    rw [(extChartAt M.model x).left_inv hs, AtlasComparison.extValue, AtlasComparison.extValue]
    exact hy.symm
  have der := ((hd.contDiffAt (ho.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt
  have eq := (der.hasFDerivWithinAt.congr_of_eventuallyEq ge
    (ge.self_of_nhdsWithin (mem_range_self _))).fderivWithin M.model.uniqueDiffWithinAt_image
  apply (K.equiv _ hn x hx).injective
  rw [LinearEquiv.apply_symm_apply]
  refine Eq.trans ?_ jac.symm
  have md := mdifferentiableAt_extChartAt (I := M.model) (x := a) hx
  have aux : components a x v = (Pi.basisFun ℝ (Fin M.dim)) i := by
    unfold components v chartFrame Geometry.extend
    have hi := isInvertible_mfderiv_extChartAt (I := M.model) (x := a) (y := x) (by rw [extChartAt_source]; exact hx)
    symm
    apply hi.inverse_apply_eq.mp
    unfold components
    rw [mfderiv_extChartAt_self]
    rfl
  simpa only [components, mfderiv, ite_eq_left md, eq, tangentEquiv, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply] using! aux.symm

open P202.Geometry.RiemannianVolume
open private chartEmbedding chartWeight measure_chart_local from
  MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.RiemannianVolume

private def Series (P : ChartPartition M) (w : M → M → ℝ) (r : ℝ) :=
  (∀ i : P.indices, let a := P.center i
    let e := extChartAt M.model a
    IntegrableOn (fun z => w a (e.symm z)) (e '' P.piece i)) ∧
  HasSum (fun i : P.indices =>
    let a := P.center i
    let e := extChartAt M.model a
    ∫ z in e '' P.piece i, w a (e.symm z)) r

private theorem volumeSeries (G : P202.MetricData.RiemannianMetric M.presentation)
    (K : FiberCoordinates M.presentation) (P : ChartPartition M) (f : C_c(M, ℝ))
    (w : M → M → ℝ)
    (hw : ∀ a x (hx : x ∈ (chart M a).source), w a x =
      f x * Real.sqrt (P202.VolumeData.gramMatrix G K (chart M a)
        (M.compatible (chart_mem_atlas _ a)) ⟨x,hx⟩).det) :
    Series P w (P202.VolumeData.integral G f) := by
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  obtain ⟨μ, hr, hfin, he, hc⟩ := measure_chart_exists G
  let : IsFiniteMeasureOnCompacts μ := ⟨hfin⟩
  have hf : Integrable f μ := f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  have hint (i : P.indices) :
      let a := P.center i
      let e := extChartAt M.model a
      IntegrableOn (fun z => w a (e.symm z)) (e '' P.piece i) := by
    let a := P.center i
    let c := chart M a
    let e := extChartAt M.model a
    have hm := M.compatible (chart_mem_atlas _ a)
    have emb : MeasurableEmbedding (chartEmbedding c) :=
      (MeasurableEmbedding.subtype_coe (isClosed_modelSet M.dim M.kind).measurableSet).comp
        ((MeasurableEmbedding.subtype_coe c.open_target.measurableSet).comp
          c.toHomeomorphSourceTarget.measurableEmbedding)
    have sub : e '' P.piece i ⊆ range (chartEmbedding c) := by
      rintro _ ⟨x,hx,rfl⟩
      have hy := P.subordinate i hx
      rw [extChartAt_source] at hy
      exact ⟨⟨x,hy⟩,(AtlasComparison.extValue M a x).symm⟩
    apply IntegrableOn.mono_set _ sub
    unfold IntegrableOn
    rw [← emb.map_comap,emb.integrable_map_iff]
    let : μ.Regular := hr
    have h := hf.integrableOn (s := c.source)
    unfold IntegrableOn at h
    rw [← map_comap_subtype_coe c.open_source.measurableSet,
      (MeasurableEmbedding.subtype_coe c.open_source.measurableSet).integrable_map_iff,
      measure_chart_local G μ he K c hm] at h
    have cw : Continuous (chartWeight G K c hm) := (density_properties G).2.2.1 K c hm
    rw [integrable_withDensity_iff_integrable_smul' cw.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h
    apply h.congr
    filter_upwards with p
    have hx : p.val ∈ e.source := by rw [show e = extChartAt M.model a from rfl,extChartAt_source]; exact p.property
    change (ENNReal.ofReal (chartWeight G K c hm p)).toReal * f p.val =
      w a (e.symm (chartEmbedding c p))
    rw [show chartEmbedding c p = e p.val from (AtlasComparison.extValue M a p.val).symm,
      e.left_inv hx,hw a _ p.property]
    unfold chartWeight
    rw [(density_coordinates G K c hm p).1, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),mul_comm]
  have hs := hasSum_integral_iUnion P.borel P.disjoint hf.integrableOn
  rw [P.covers, setIntegral_univ, he] at hs
  refine ⟨hint, ?_⟩
  apply HasSum.congr_fun hs
  intro i
  let a := P.center i
  let c := chart M a
  let e := extChartAt M.model a
  have hm := M.compatible (chart_mem_atlas _ a)
  have sub : P.piece i ⊆ c.source := by simpa only [extChartAt_source] using P.subordinate i
  have emb : MeasurableEmbedding (fun x : c.source => (c x.val).val) :=
    (MeasurableEmbedding.subtype_coe (isClosed_modelSet M.dim M.kind).measurableSet).comp
      ((MeasurableEmbedding.subtype_coe c.open_target.measurableSet).comp
        c.toHomeomorphSourceTarget.measurableEmbedding)
  have meas : MeasurableSet (e '' P.piece i) := by
    convert emb.measurableSet_image' (measurable_subtype_coe (P.borel i) :
      MeasurableSet ((Subtype.val : c.source → M) ⁻¹' P.piece i)) using 1
    ext z
    exact ⟨fun ⟨x,hx,h⟩ => ⟨⟨x,sub hx⟩,hx,(AtlasComparison.extValue M a x).symm.trans h⟩,
      fun ⟨x,hx,h⟩ => ⟨x.val,hx,(AtlasComparison.extValue M a x.val).trans h⟩⟩
  symm
  change (∫ x in P.piece i, f x ∂μ) = ∫ z in e '' P.piece i, w a (e.symm z)
  rw [← integral_indicator (P.borel i), (hc K c hm).2 _ (hf.indicator (P.borel i))
    (fun x hx => sub (by by_contra hn; exact hx (indicator_of_notMem hn _))), ← integral_indicator meas]
  congr 1
  funext z
  by_cases hz : z ∈ e '' P.piece i
  · obtain ⟨x,hx,rfl⟩ := hz
    rw [indicator_of_mem (mem_image_of_mem e hx), e.left_inv (P.subordinate i hx),
      hw a x (sub hx)]
    change P202.VolumeData.chartIntegrand G _ K c hm (extChartAt M.model a x) = _
    rw [AtlasComparison.extValue]
    simp [P202.VolumeData.chartIntegrand, extendModel, c, (chart M a x).property,
      (chart M a).map_source (sub hx), (chart M a).left_inv (sub hx), hx]
  · rw [indicator_of_notMem hz]
    unfold P202.VolumeData.chartIntegrand extendModel
    split
    · dsimp only
      split
      · rename_i h ht
        have hn : c.symm ⟨z,h⟩ ∉ P.piece i := fun hy =>
          hz ⟨_,hy,(AtlasComparison.extValue M a _).trans (congrArg Subtype.val (c.right_inv ht))⟩
        rw [indicator_of_notMem hn, zero_mul]
      · rfl
    · rfl

private theorem sumVolume (G : P202.MetricData.RiemannianMetric M.presentation)
    (K : FiberCoordinates M.presentation) (P : ChartPartition M) (f : C_c(M, ℝ))
    (w : M → M → ℝ)
    (hw : ∀ a x (hx : x ∈ (chart M a).source), w a x =
      f x * Real.sqrt (P202.VolumeData.gramMatrix G K (chart M a)
        (M.compatible (chart_mem_atlas _ a)) ⟨x,hx⟩).det) :
    P202.VolumeData.integral G f = chartSum P w := by
  exact (volumeSeries G K P f w hw).2.tsum_eq.symm

theorem volumeComparison : Specs.IndexGeometry.GEO12.Integration.volumeComparison := by
  intro M g G h P f
  let K := (P202.MetricData.tangentStructure M.presentation).fiberCoordinates
  apply sumVolume G K P f
  intro a x hx
  unfold weight P202.VolumeData.gramMatrix
  unfold SameMetric at h
  simp only [frameCoords, h]

private abbrev Chart (M : Manifold) := ModelData.ModelChart M.dim M.kind M
private abbrev Valid (M : Manifold) (c : Chart M) := c ∈ M.presentation.smoothStructure.val

/-- Divide by an auxiliary positive metric density. The quotient is a global
continuous scalar because both coefficients transform by the absolute Jacobian. -/
private theorem ratio (G : P202.MetricData.RiemannianMetric M.presentation)
    (K : FiberCoordinates M.presentation)
    (q : ∀ c : Chart M, Valid M c → c.source → ℝ)
    (cont : ∀ c hc, Continuous (q c hc))
    (trans : ∀ (c d : Chart M) hc hd (p : ↥(c.source ∩ d.source)),
      q c hc ⟨p.val,p.property.1⟩ =
        |OrientationData.transitionDeterminant K c d hc hd p| * q d hd ⟨p.val,p.property.2⟩)
    (T : Set M) (ht : IsCompact T)
    (zero : ∀ (c : Chart M) hc (p : c.source), p.val ∉ T → q c hc p = 0) :
    ∃ f : C_c(M, ℝ), ∀ (c : Chart M) hc (p : c.source), q c hc p =
      f p.val * densityCoefficient K c hc p (P202.VolumeData.density G p.val) := by
  let r := fun (c : Chart M) (hc : Valid M c) (p : c.source) =>
    densityCoefficient K c hc p (P202.VolumeData.density G p.val)
  have pos (c) (hc) (p) : 0 < r c hc p :=
    by unfold r; rw [(density_coordinates G K c hc p).1]; exact (density_coordinates G K c hc p).2
  let u := fun (c : Chart M) (hc : Valid M c) (p : c.source) => q c hc p / r c hc p
  let f := fun x : M => u (chart M x) (M.compatible (chart_mem_atlas _ x)) ⟨x,mem_chart_source _ x⟩
  have eq (c : Chart M) (hc) (p : c.source) : f p.val = u c hc p := by
    let d := chart M p.val
    have hd := M.compatible (chart_mem_atlas _ p.val)
    let y : d.source := ⟨p.val,mem_chart_source _ _⟩
    let z : ↥(c.source ∩ d.source) := ⟨p.val,p.property,y.property⟩
    let j := |OrientationData.transitionDeterminant K c d hc hd z|
    have hr : r c hc p = j * r d hd y :=
      density_overlap G K d c hd hc ⟨p.val,y.property,p.property⟩
    have hq : q c hc p = j * q d hd y := trans c d hc hd z
    have hj : j ≠ 0 := fun hj => (pos c hc p).ne' (by rw [hr,hj,zero_mul])
    change q d hd y / r d hd y = q c hc p / r c hc p
    rw [hq,hr,mul_div_mul_left _ _ hj]
  have cf : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro x
    let c := chart M x
    have hc := M.compatible (chart_mem_atlas _ x)
    have h : ContinuousOn f c.source := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact ((cont c hc).div ((density_properties G).2.2.1 K c hc)
        (fun p => (pos c hc p).ne')).congr (fun p => (eq c hc p).symm)
    exact h.continuousAt (c.open_source.mem_nhds (mem_chart_source _ _))
  have hf : HasCompactSupport f := by
    apply ht.of_isClosed_subset isClosed_closure
    apply closure_minimal _ ht.isClosed
    intro x hx
    by_contra hn
    apply hx
    unfold f u
    rw [zero _ _ _ hn,zero_div]
  refine ⟨⟨⟨f,cf⟩,hf⟩, fun c hc p => ?_⟩
  change q c hc p = f p.val * r c hc p
  rw [eq c hc p]
  exact (div_mul_cancel₀ _ (pos c hc p).ne').symm

theorem densityComparison : Specs.IndexGeometry.GEO12.Integration.densityComparison := by
  intro M K ρ P w hw
  obtain ⟨G⟩ := P202.Geometry.SmoothMetrics.exists_metric M.presentation
  obtain ⟨f,hf⟩ := ratio G K (fun c hc p => densityCoefficient K c hc p (ρ.field p.val))
    (ρ.continuous K)
    (fun c d hc hd p => MetricVolumeResults.density_transition K d c hd hc
      ⟨p.val,p.property.2,p.property.1⟩ (ρ.field p.val))
    _ ρ.compact_support (by
      intro c hc p hp
      have hz : ρ.field p.val = 0 := by
        by_contra hn
        exact hp (subset_closure hn)
      rw [hz,map_zero])
  have eq : ρ = P202.VolumeData.compactMetricDensity G f := by
    apply DensityIntegralResults.compactDensity_ext
    funext x
    have hc := M.compatible (chart_mem_atlas _ x)
    let p : (chart M x).source := ⟨x,mem_chart_source _ x⟩
    apply (MetricVolumeResults.densityCoefficient_bijective K (chart M x) hc p).1
    change densityCoefficient K _ hc p (ρ.field x) =
      densityCoefficient K _ hc p (f x • P202.VolumeData.density G x)
    exact hf _ hc p
  rw [eq]
  apply sumVolume G K P f
  intro a x hx
  rw [hw a x hx,hf,(density_coordinates G K _ _ _).1]

private theorem formSeries (o : Orientation M) (O : OrientationData.Orientation M.presentation)
    (s : OrientationData.SignedCharts M.presentation) (hs : OrientationData.RepresentsSignedCharts O.val s)
    (I : CompactTopForm M.presentation → ℝ) (hI : GlobalIntegrationData.IsIntegral O I)
    (K : FiberCoordinates M.presentation) (α : CompactTopForm M.presentation)
    (v : M → M → ℝ) (P : ChartPartition M)
    (hsign : ∀ a x (hx : x ∈ (chart M a).source), chartSign o a x =
      OrientationData.signValue (s.sign (chart M a) (M.compatible (chart_mem_atlas _ a)) ⟨x,hx⟩))
    (hform : ∀ a x (hx : x ∈ (chart M a).source), v a x =
      topCoefficient K (chart M a) (M.compatible (chart_mem_atlas _ a)) x hx α.field) :
    Series P (fun a x => chartSign o a x * v a x) (I α) := by
  obtain ⟨G⟩ := P202.Geometry.SmoothMetrics.exists_metric M.presentation
  let q := fun (c : Chart M) (hc : Valid M c) (p : c.source) =>
    OrientationData.signValue (s.sign c hc p) * topCoefficient K c hc p.val p.property α.field
  obtain ⟨f,hf⟩ := ratio G K q
    (fun c hc => ((s.locallyConstant c hc).comp OrientationData.signValue).continuous.mul
      (α.continuous K c hc))
    (by
      intro c d hc hd p
      unfold q
      rw [LocalIntegrationResults.coefficient_transition M.presentation K c d hc hd p]
      exact LocalIntegrationResults.signed_coefficient_identity _ _ _ _ (s.compatible K c d hc hd p))
    _ α.compact_support (by
      intro c hc p hp
      have hz : α.field p.val = 0 := by
        by_contra hn
        exact hp (subset_closure hn)
      simp [q,topCoefficient,hz])
  have he : I α = P202.VolumeData.integral G f := by
    obtain ⟨L⟩ := DensityIntegralResults.integrationPartition_exists M.presentation
    let D := P202.VolumeData.compactMetricDensity G f
    have hi := (densityIntegral_properties M.presentation).1
    obtain ⟨σ,t,hσ,_,_,_,_,hD⟩ := DensityIntegralResults.locally_finite_localization
      M.presentation _ hi D L.weight K (fun i => i.val) (fun i => i.property)
      L.continuous L.locallyFinite L.subordinate
      ⟨univ,isOpen_univ,subset_univ _,fun p _ => L.sum_one p⟩
    have ha := GlobalIntegrationResults.localization M.presentation O I hI s hs K
      (fun i => i.val) (fun i => i.property) L.weight α
      ⟨L.continuous,L.locallyFinite,L.subordinate,univ,isOpen_univ,subset_univ _,
        fun p _ => L.sum_one p⟩
    refine ha.trans (Eq.trans ?_ hD.symm)
    apply finsum_congr
    intro i
    rw [hσ]
    unfold LocalIntegrationData.coordinateIntegral DensityIntegrationData.coordinateIntegral
    congr 1
    funext z
    unfold signedCoordinateCoefficient coordinateDensity extendModel modelSignedCoefficient
    split
    · dsimp only
      split
      · rename_i h ht
        have hq := hf i.val i.property ⟨i.val.symm ⟨z,h⟩,i.val.map_target ht⟩
        unfold q at hq
        let p : i.val.source := ⟨i.val.symm ⟨z,h⟩,i.val.map_target ht⟩
        have hw := GlobalIntegrationResults.topCoefficient_weight K i.val i.property p.val p.property (L.weight i) α.field
        exact (congrArg (OrientationData.signValue (s.sign i.val i.property p) * ·) hw).trans
          ((mul_left_comm _ _ _).trans (congrArg (L.weight i p.val * ·) hq))
      · rfl
    · rfl
  rw [he]
  apply volumeSeries G K P f
  intro a x hx
  rw [hsign a x hx,hform a x hx]
  exact (hf (chart M a) (M.compatible (chart_mem_atlas _ a)) ⟨x,hx⟩).trans
    (congrArg (f x * ·) (density_coordinates G K _ _ _).1)

theorem formComparison : Specs.IndexGeometry.GEO12.Integration.formComparison := by
  intro M o O s hs I hI K α β P hsign hform
  exact (formSeries o O s hs I hI K α (fun a x => β x (chartFrame a x)) P hsign hform).2.tsum_eq.symm

/-- Apply the divergence theorem directly to the GEO12 chart sum. The
boundary metric is induced by inclusion and the normal points outwards. -/
theorem chartDivergence (g : RiemannianMetric M)
    (G : P202.MetricData.RiemannianMetric M.presentation) (hg : SameMetric g G)
    (C : Connection (tangentBundle M.presentation)) (hc : P202.LeviCivitaData.IsLeviCivita G C)
    (b : BoundaryGeometry G) (X : Field M.presentation) (Y : TangentField M)
    (hx : ∀ x, X.val x = tangentEquiv M x (Y x))
    (hd : ∀ x v, pointDerivative C X.val x (tangentEquiv M x v) =
        tangentEquiv M x (leviCivita g Y x v))
    (hs : IsCompact (ModelData.sectionSupport X.val)) (P : ChartPartition M) :
    ∃ Q : C_c(intrinsicBoundary M.presentation, ℝ),
      (∀ p, Q p = g.g p.val (Y p.val) ((tangentEquiv M p.val).symm (b.normal p))) ∧
      chartSum P (fun a x => Geometry.divergence g Y x * weight g a x) =
        P202.VolumeData.integral b.metric Q := by
  obtain ⟨F,Q,hF,hQ,he⟩ := P202.Geometry.DivergenceGreen.divergence_theorem G C hc b X hs
  refine ⟨Q, fun p => ?_, ?_⟩
  · rw [hQ, flux, hx, ← hg, LinearEquiv.apply_symm_apply]
  · rw [volumeComparison M g G hg P F] at he
    simp_rw [hF, divergenceComparison M g G hg C X Y hd] at he
    exact he

theorem complexFormComparison : Specs.IndexGeometry.GEO12.Integration.complexFormComparison := by
  intro M o O s hs I hI K u v α P hsign hu hv
  let A := fun a x => α x (chartFrame a x)
  have hr := formSeries o O s hs I hI K u (fun a x => (A a x).re) P hsign hu
  have hi := formSeries o O s hs I hI K v (fun a x => (A a x).im) P hsign hv
  let e := fun i : P.indices => extChartAt M.model (P.center i)
  let T := fun i => e i '' P.piece i
  let B := fun i z => chartSign o (P.center i) ((e i).symm z) • A (P.center i) ((e i).symm z)
  have h (i) : IntegrableOn (B i) (T i) := by
    apply Integrable.re_im_iff.mp
    change IntegrableOn (fun z => (B i z).re) (T i) ∧ IntegrableOn (fun z => (B i z).im) (T i)
    simp only [B, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    exact ⟨hr.1 i,hi.1 i⟩
  change _ = ∑' i, ∫ z in T i, B i z
  symm
  apply HasSum.tsum_eq
  apply (Complex.hasSum_iff _ _).mpr
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, sub_zero,
    zero_add, add_zero]
  constructor
  · apply hr.2.congr_fun
    intro i
    refine (Complex.reCLM.integral_comp_comm (h i)).symm.trans ?_
    exact congrArg (fun f : Model M → ℝ => ∫ z in T i, f z) (funext fun z => Complex.smul_re (chartSign o (P.center i) ((e i).symm z)) (A (P.center i) ((e i).symm z)))
  · apply hi.2.congr_fun
    intro i
    refine (Complex.imCLM.integral_comp_comm (h i)).symm.trans ?_
    exact congrArg (fun f : Model M → ℝ => ∫ z in T i, f z) (funext fun z => Complex.smul_im (chartSign o (P.center i) ((e i).symm z)) (A (P.center i) ((e i).symm z)))

open BundleOperationsData ExteriorDerivativeData

theorem restriction : Specs.IndexGeometry.GEO12.Integration.restriction :=
  FormPullbackResults.pullback_apply

private def E (K : FiberCoordinates M.presentation) (c : Chart M) (hc : Valid M c)
    (x : M) (hx : x ∈ c.source) :=
  (tangentEquiv M x).trans (K.equiv c hc x hx)

private theorem compEq (K : FiberCoordinates M.presentation) (a x : M)
    (hx : x ∈ (chart M a).source) (v : Tangent M x) :
    components a x v = E K (chart M a) (M.compatible (chart_mem_atlas _ a)) x hx v := by
  let e := E K (chart M a) (M.compatible (chart_mem_atlas _ a)) x hx
  have eq : (mfderiv M.model 𝓘(ℝ, Model M) (extChartAt M.model a) x).toLinearMap.comp
      e.symm.toLinearMap = LinearMap.id (R := ℝ) (M := Model M) := by
    apply (Pi.basisFun ℝ (Fin M.dim)).ext
    intro i
    change components a x ((tangentEquiv M x).symm ((K.equiv (chart M a) (M.compatible (chart_mem_atlas _ a)) x hx).symm ((Pi.basisFun ℝ (Fin M.dim)) i))) = _
    rw [frameCoords, LinearEquiv.symm_apply_apply]
    unfold components chartFrame Geometry.extend
    have hi := isInvertible_mfderiv_extChartAt (I := M.model) (x := a) (y := x)
      (by rw [extChartAt_source]; exact hx)
    symm
    apply hi.inverse_apply_eq.mp
    unfold components
    rw [mfderiv_extChartAt_self]
    rfl
  have h := LinearMap.congr_fun eq (e v)
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at h
  exact h

private def cb (K : FiberCoordinates M.presentation) (c : Chart M) (hc : Valid M c)
    (x : M) : Frame M x :=
  if hx : x ∈ c.source then (Pi.basisFun ℝ (Fin M.dim)).map (E K c hc x hx).symm
  else basis x

private theorem cbSmooth (K : FiberCoordinates M.presentation) (c : Chart M) (hc : Valid M c) :
    FrameOn M c.source (cb K c hc) := by
  intro i x hx
  apply ContMDiffAt.contMDiffWithinAt
  apply (Bundle.contMDiffAt_section (s := fun y => cb K c hc y i) x).mpr
  let d := chart M x
  have hd := M.compatible (chart_mem_atlas _ x)
  have hxd : x ∈ d.source := mem_chart_source _ _
  obtain ⟨U,ho,hu,A,hA,he⟩ := SmoothManifolds.TangentBundle.transition_smooth
    M.presentation K c d hc hd x hx hxd
  have hid := (AtlasComparison.maps M M id).mp contMDiff_id
  obtain ⟨W,hw,hxw,H,hH,hf⟩ := (hid x).2 d hd c hc hxd hx
  have ha := (hA.contDiffAt (ho.mem_nhds hu)).clm_apply
    (contDiffAt_const (c := Pi.basisFun ℝ (Fin M.dim) i))
  have hxe : H (extChartAt M.model x x) = (c x).val := by
    rw [AtlasComparison.extValue]; exact hf.self_of_nhds
  rw [← hxe] at ha
  change (chart M x x).val ∈ W at hxw
  rw [← AtlasComparison.extValue] at hxw
  have hh := (ha.comp _ (hH.contDiffAt (hw.mem_nhds hxw))).comp_contMDiffAt
    (contMDiffAt_extChartAt (I := M.model) (x := x))
  apply hh.congr_of_eventuallyEq
  filter_upwards [hf,c.open_source.mem_nhds hx,d.open_source.mem_nhds hxd,
    (continuous_subtype_val.continuousAt.comp (c.continuousAt hx)).preimage_mem_nhds
      (ho.mem_nhds hu)] with y hy hyc hyd hyu
  let t := trivializationAt (Model M) (TangentSpace M.model) x
  have ht : y ∈ t.baseSet := by unfold t; rw [TangentBundle.trivializationAt_baseSet]; exact hyd
  change (t ⟨y,cb K c hc y i⟩).2 = A (H (extChartAt M.model x y)) _
  rw [← t.continuousLinearMapAt_apply_of_mem ℝ ht, TangentBundle.continuousLinearMapAt_trivializationAt hyd,
    AtlasComparison.extValue, show H (chart M x y).val = (c y).val from hy]
  rw [he y hyc hyd hyu]
  change components x y _ = _
  rw [compEq K x y hyd]
  simp only [cb, dite_eq_left hyc, Module.Basis.map_apply, E, LinearEquiv.trans_apply,
    LinearEquiv.symm_trans_apply, LinearEquiv.apply_symm_apply]
  rfl

private theorem cbFrame (K : FiberCoordinates M.presentation) (a x : M)
    (hx : x ∈ (chart M a).source) :
    ⇑(cb K (chart M a) (M.compatible (chart_mem_atlas _ a)) x) = chartFrame a x := by
  funext i
  simp only [cb, dite_eq_left hx, Module.Basis.map_apply, E, LinearEquiv.symm_trans_apply,
    frameCoords, LinearEquiv.symm_apply_apply]

private theorem cbDet (K J : FiberCoordinates M.presentation) (c d : Chart M)
    (hc : Valid M c) (hd : Valid M d) (p : ↥(c.source ∩ d.source)) :
    ((cb K d hd p.val).toMatrix (cb K c hc p.val)).det =
      OrientationData.transitionDeterminant J c d hc hd p := by
  unfold OrientationData.transitionDeterminant
  rw [SmoothManifolds.TangentBundle.chartCoordinates_unique (J.isCoordinates c hc _ p.property.1)
    (K.isCoordinates c hc _ p.property.1),
    SmoothManifolds.TangentBundle.chartCoordinates_unique (J.isCoordinates d hd _ p.property.2)
    (K.isCoordinates d hd _ p.property.2),
    ← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin M.dim))]
  congr 1
  ext i j
  simp only [cb, dite_eq_left p.property.1, dite_eq_left p.property.2, Module.Basis.toMatrix_apply,
    Module.Basis.map_repr, Module.Basis.map_apply, LinearMap.toMatrix_apply, E,
    LinearEquiv.symm_trans_apply, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_symm]

open P202.Geometry.RiemannianVolume

private theorem getRatio (μ : PositiveDensity M) (f : C_c(M, ℝ)) (K : FiberCoordinates M.presentation)
    (G : P202.MetricData.RiemannianMetric M.presentation) :
    ∃ u : C_c(M, ℝ), ∀ (c : Chart M) hc (p : c.source),
      f p.val * μ.value p.val (cb K c hc p.val) =
        u p.val * densityCoefficient K c hc p (P202.VolumeData.density G p.val) := by
  let q := fun (c : Chart M) (hc : Valid M c) (p : c.source) =>
    f p.val * μ.value p.val (cb K c hc p.val)
  exact ratio G K q (by
    intro c hc
    exact (f.continuous.comp continuous_subtype_val).mul
      (continuousOn_iff_continuous_domRestrict.mp
        (μ.smooth _ c.open_source _ (cbSmooth K c hc)).continuousOn))
    (by
      intro c d hc hd p
      unfold q
      rw [μ.change p.val (cb K d hd p.val) (cb K c hc p.val), cbDet K K c d hc hd p, mul_left_comm])
    (tsupport f) f.hasCompactSupport (by
      intro c hc p hp
      have h : f p.val = 0 := by by_contra hn; exact hp (subset_closure hn)
      simp [q,h])

private theorem metricCoeff (K : FiberCoordinates M.presentation) (G : P202.MetricData.RiemannianMetric M.presentation) (u : C_c(M, ℝ)) (c : Chart M) (hc : Valid M c) (p : c.source) :
    densityCoefficient K c hc p ((P202.VolumeData.compactMetricDensity G u).field p.val) =
    u p.val * densityCoefficient K c hc p (P202.VolumeData.density G p.val) := by
  exact (densityCoefficient K c hc p).map_smul (u p.val) (P202.VolumeData.density G p.val)

private theorem realDensity (μ : PositiveDensity M) (f : C_c(M, ℝ)) (K : FiberCoordinates M.presentation) :
    ∃ ρ : CompactDensity M.presentation, ∀ (c : Chart M) (hc : Valid M c) (p : c.source),
      densityCoefficient K c hc p (ρ.field p.val) = f p.val * μ.value p.val (cb K c hc p.val) := by
  obtain ⟨G⟩ := P202.Geometry.SmoothMetrics.exists_metric M.presentation
  obtain ⟨u,hu⟩ := getRatio μ f K G
  exact ⟨P202.VolumeData.compactMetricDensity G u, fun c hc p =>
    (metricCoeff K G u c hc p).trans (hu c hc p).symm⟩

theorem positiveDensity : Specs.IndexGeometry.GEO12.Integration.positiveDensity := by
  intro M μ f K
  obtain ⟨ρ,hρ⟩ := realDensity μ f K
  refine ⟨ρ,fun a x hx => ?_⟩
  refine (hρ (chart M a) (M.compatible (chart_mem_atlas _ a)) ⟨x,hx⟩).trans ?_
  apply congrArg (f x * ·)
  refine (μ.change x (basis x) (cb K (chart M a) (M.compatible (chart_mem_atlas _ a)) x)).trans ?_
  rw [cbFrame K a x hx]
  rfl

private theorem sg (r : ℝ) (hr : |r| = 1) :
    OrientationData.signValue (decide (0 < r)) = r := by
  rcases (abs_eq zero_le_one).mp hr with rfl|rfl <;> norm_num [OrientationData.signValue]

theorem signedCharts : Specs.IndexGeometry.GEO12.Integration.signedCharts := by
  intro M o
  let K := (P202.MetricData.tangentStructure M.presentation).fiberCoordinates
  let r := fun (c : Chart M) (hc : Valid M c) (p : c.source) => o.sign p.val (cb K c hc p.val)
  let s : OrientationData.SignedCharts M.presentation := {
    sign := fun c hc p => decide (0 < r c hc p)
    locallyConstant := by
      intro c hc
      apply (IsLocallyConstant.iff_eventually_eq _).mpr
      intro p
      have h : Continuous (r c hc) := continuousOn_iff_continuous_domRestrict.mp
        (o.continuous _ c.open_source _ (cbSmooth K c hc))
      have hn : r c hc p ≠ 0 := abs_pos.mp (by rw [show |r c hc p| = 1 from o.unit _ _]; norm_num)
      rcases hn.lt_or_gt with h₁|h₁
      · filter_upwards [h.continuousAt.eventually (gt_mem_nhds h₁)] with y hy
        simp [h₁.not_gt, (show r c hc y < 0 from hy).not_gt]
      · filter_upwards [h.continuousAt.eventually (lt_mem_nhds h₁)] with y hy
        simp [h₁, (show 0 < r c hc y from hy)]
    compatible := by
      intro J c d hc hd p
      simp only [r,sg _ (o.unit _ _)]
      rw [o.change p.val (cb K d hd p.val) (cb K c hc p.val), ← cbDet K J c d hc hd p]
      have hn : ((cb K d hd p.val).toMatrix (cb K c hc p.val)).det ≠ 0 :=
        ((cb K d hd p.val).isUnit_det (cb K c hc p.val)).ne_zero
      rcases hn.lt_or_gt with h|h
      · simp [h.not_gt,sign_neg h]
      · simp [h,sign_pos h] }
  obtain ⟨O,hO,_⟩ := OrientationResults.signed_orientation M.presentation s
  refine ⟨O,s,hO,fun a x hx => ?_⟩
  unfold chartSign
  simp only [s, r, sg _ (o.unit _ _)]
  rw [o.change x (basis x) (cb K (chart M a) (M.compatible (chart_mem_atlas _ a)) x),
    ← cbFrame K a x hx]
  rfl

private theorem coeffEval {W : Type} [AddCommGroup W] [Module ℝ W] {n k : ℕ}
    (b : Module.Basis (Fin n) ℝ W) (I : ExteriorData.Index n k)
    (u : ExteriorData.Fiber W k) :
    (b.dualBasis.exteriorPower k).repr u I =
      ExteriorData.evaluate W k u (b ∘ powersetCard.ofFinEmbEquiv.symm I) := by
  rw [FormPullbackResults.evaluate_eq_pairing]
  change _ = exteriorPower.pairingDual ℝ W k u (exteriorPower.ιMulti_family ℝ k b I)
  rw [← exteriorPower.basis_apply]
  let B := b.dualBasis.exteriorPower k
  conv_rhs => rw [← B.sum_repr u]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, B,
    exteriorPower.pairingDual_apply_dualBasis_exteriorPower, Module.Basis.dualBasis_apply,
    Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
  simp

private theorem represent {V : Type} [RCLike V] {k : ℕ}
    (L : V →L[ℝ] ℝ) (α : ∀ x : M, FormAt x V k) :
    ∃ w : ExteriorData.Field M.presentation k, ModelData.sectionSupport w ⊆ ModelData.sectionSupport α ∧
      ∀ x v, ExteriorData.evaluate (TangentData.TangentSpace M.presentation x) k (w x) v =
        L (α x (fun i => (tangentEquiv M x).symm (v i))) := by
  let T := TangentData.TangentSpace M.presentation
  have bij (x : M) : Function.Bijective (ExteriorData.evaluate (T x) k) := by
    let : FiniteDimensional ℝ (T x) := FiniteDimensional.of_injective
      (coords M x).toLinearMap (coords M x).injective
    exact ExteriorAlgebraResults.alternating_interpretation (T x) k
  let a := fun x => L.toLinearMap.compAlternatingMap
    ((α x).compLinearMap (tangentEquiv M x).symm.toLinearMap)
  choose w hw using fun x => (bij x).2 (a x)
  refine ⟨w,closure_mono ?_,fun x v => ?_⟩
  · intro x hx h
    apply hx
    apply (bij x).1
    rw [hw, map_zero]
    ext v
    change L (α x _) = 0
    rw [show α x = 0 from h]
    exact map_zero L
  · rw [hw]
    rfl

private theorem coeffAt {n k : ℕ} {a : ModelKind} {B : Type} [TopologicalSpace B]
    {S : SmoothManifold n a B} (C : CotangentBundle S) (w : ExteriorData.Field S k)
    (c : ModelData.ModelChart n a B) (hc : c ∈ S.smoothStructure.val) (p : c.source)
    (I : ExteriorData.Index n k) :
    ExteriorData.coefficients C k c hc w p I =
      ExteriorData.evaluate (TangentData.TangentSpace S p.val) k (w p.val)
        (fun i => (C.tangent.fiberCoordinates.equiv c hc p.val p.property).symm
          (Pi.basisFun ℝ (Fin n) (powersetCard.ofFinEmbEquiv.symm I i))) := by
  let b := (Pi.basisFun ℝ (Fin n)).map (C.tangent.fiberCoordinates.equiv c hc p.val p.property).symm
  have h := @coeffEval (TangentData.TangentSpace S p.val) _ _ n k b I (w p.val)
  have he : (b ∘ powersetCard.ofFinEmbEquiv.symm I) = (fun i => (C.tangent.fiberCoordinates.equiv c hc p.val p.property).symm (Pi.basisFun ℝ (Fin n) (powersetCard.ofFinEmbEquiv.symm I i))) := by
    funext i
    exact Module.Basis.map_apply _ _ _
  rw [he] at h
  exact h

section Transport
variable {V : Type} [RCLike V] {k : ℕ}
  (C : CotangentBundle M.presentation) (L : V →L[ℝ] ℝ) (α : ∀ x : M, FormAt x V k)
  (ha : ∀ U, IsOpen U → ∀ X : Fin k → TangentField M, (∀ i, VectorFieldOn M U (X i)) →
      ScalarOn M U (fun x => α x (fun i => X i x)))
  (w : ExteriorData.Field M.presentation k)
  (hw : ∀ x v, ExteriorData.evaluate (TangentData.TangentSpace M.presentation x) k (w x) v =
        L (α x (fun i => (tangentEquiv M x).symm (v i))))

include ha hw in
private theorem regular : IsRegularField C 1 k w := by
  apply ExteriorDerivativeResults.regularField_mono C k (show (1 : ℕ∞) ≤ ⊤ from le_top)
  intro c hc
  apply (ExteriorDerivativeResults.locallySmoothAlong_chart_iff c hc _).mpr
  intro p
  apply FrameData.VectorSmoothAt.pi
  intro I
  let K := C.tangent.fiberCoordinates
  let j := powersetCard.ofFinEmbEquiv.symm I
  let X := fun (i : Fin k) (y : M) => cb K c hc y (j i)
  let g := fun y => L (α y (fun i => X i y))
  have hg : ScalarOn M c.source g :=
    L.contMDiff.comp_contMDiffOn (ha _ c.open_source X (fun i => cbSmooth K c hc (j i)))
  have he : (fun q : c.source => ExteriorData.coefficients C k c hc w q I) =
      (fun q : c.source => g q.val) := by
    funext q
    rw [coeffAt,hw]
    simp only [g,X,cb,dite_eq_left q.property,Module.Basis.map_apply,E,
      LinearEquiv.symm_trans_apply,j,K]
  rw [he]
  exact ExteriorDerivativeResults.vectorSmoothAt_restrict _ _ c.open_source g p
    ((scalarContDiffAt_iff _ _ _ _).mp
      ((AtlasComparison.scalars M _ c.open_source g).mp hg p.val p.property))

private theorem component_deriv (x : M) (g : M → V)
    (hg : ContMDiffAt M.model 𝓘(ℝ, V) ∞ g x) (H : Model M → ℝ)
    (hd : DifferentiableAt ℝ H (chart M x x).val)
    (he : (fun y => H (chart M x y).val) =ᶠ[𝓝 x] (L ∘ g)) (v : Tangent M x) :
    fderiv ℝ H (chart M x x).val (components x x v) =
      L (mfderiv M.model 𝓘(ℝ, V) g x v) := by
  have hL : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ L (g x) := L.contMDiff _
  have h : L ∘ g =ᶠ[𝓝 x] H ∘ extChartAt M.model x := by
    filter_upwards [he] with y hy
    simp only [Function.comp_apply,AtlasComparison.extValue]
    exact hy.symm
  have hd' : MDifferentiableAt 𝓘(ℝ, Model M) 𝓘(ℝ, ℝ) H (extChartAt M.model x x) := by
    rw [AtlasComparison.extValue,mdifferentiableAt_iff_differentiableAt]; exact hd
  have heq := h.mfderiv_eq (I := M.model) (I' := 𝓘(ℝ, ℝ))
  rw [mfderiv_comp x (hL.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp)),
    mfderiv_comp x hd' (mdifferentiableAt_extChartAt (mem_chart_source _ _)),
    mfderiv_eq_fderiv, mfderiv_eq_fderiv, ContinuousLinearMap.fderiv, AtlasComparison.extValue] at heq
  exact (congrArg (fun f => f v) heq).symm

private theorem extCoords (K : FiberCoordinates M.presentation) (x y : M)
    (hy : y ∈ (chart M x).source) (v : Tangent M x) :
    (K.equiv (chart M x) (M.compatible (chart_mem_atlas _ x)) y hy).symm (components x x v) =
    tangentEquiv M y (Geometry.extend x v y) := by
  apply (K.equiv _ (M.compatible (chart_mem_atlas _ x)) y hy).injective
  rw [LinearEquiv.apply_symm_apply]
  change _ = E K _ _ y hy _
  rw [← compEq]
  unfold components Geometry.extend
  have hi := isInvertible_mfderiv_extChartAt (I := M.model) (x := x) (y := y)
    (by rw [extChartAt_source]; exact hy)
  exact hi.inverse_apply_eq.mp rfl

private theorem smoothExt (x : M) (v : Tangent M x) :
    VectorFieldOn M (chart M x).source (Geometry.extend x v) := by
  intro y hy
  apply ContMDiffAt.contMDiffWithinAt
  let t := trivializationAt (Model M) (TangentSpace M.model) x
  have ht : y ∈ t.baseSet := by unfold t; rw [TangentBundle.trivializationAt_baseSet]; exact hy
  apply (t.contMDiffAt_section_iff (s := Geometry.extend x v) ht).mpr
  apply (contMDiffAt_const (c := components x x v)).congr_of_eventuallyEq
  filter_upwards [(chart M x).open_source.mem_nhds hy] with z hz
  have ht' : z ∈ t.baseSet := by unfold t; rw [TangentBundle.trivializationAt_baseSet]; exact hz
  rw [← t.continuousLinearMapAt_apply_of_mem ℝ ht', TangentBundle.continuousLinearMapAt_trivializationAt hz]
  have hi := isInvertible_mfderiv_extChartAt (I := M.model) (x := x) (y := z)
    (by rw [extChartAt_source]; exact hz)
  exact (hi.inverse_apply_eq.mp rfl).symm

end Transport

private theorem evaluateCoefficients {n k : ℕ} {a : ModelKind} {B : Type} [TopologicalSpace B]
    {S : SmoothManifold n a B} (C : CotangentBundle S) (w : ExteriorData.Field S k)
    (c : ModelData.ModelChart n a B) (hc : c ∈ S.smoothStructure.val) (p : c.source)
    (v : Fin k → ModelData.Euclidean n) :
    ExteriorDerivativeResults.Euclidean.coefficientAlternatingEquiv n k
      (fun I => ExteriorData.coefficients C k c hc w p I) v =
    ExteriorData.evaluate (TangentData.TangentSpace S p.val) k (w p.val)
      (fun i => (C.tangent.fiberCoordinates.equiv c hc p.val p.property).symm (v i)) := by
  have h := @ExteriorDerivativeResults.coefficientAlternating_evaluate
    (TangentData.TangentSpace S p.val) _ _ n k
    (C.tangent.fiberCoordinates.equiv c hc p.val p.property) (w p.val) v
  exact h

theorem formTransport : Specs.IndexGeometry.GEO12.Integration.formTransport := by
  intro M C k V _ L α ha
  obtain ⟨w,hs,hw⟩ := represent L α
  have hreg := regular C L α ha w hw
  refine ⟨w,hreg,hs,hw,?_⟩
  intro η hη x v
  let c := chart M x
  have hc := M.compatible (chart_mem_atlas _ x)
  have hx : x ∈ c.source := mem_chart_source _ _
  obtain ⟨U,ho,hu,F,hF,he⟩ := hreg c hc ⟨x,hx⟩
  let K := C.tangent.fiberCoordinates
  let e := ExteriorDerivativeResults.Euclidean.coefficientAlternatingEquiv M.dim k
  let z := fun i => components x x (v i)
  have hvec : (fun i => tangentEquiv M x (v i)) =
      fun i => (K.equiv c hc x hx).symm (z i) := by
    funext i
    apply (K.equiv c hc x hx).injective
    rw [LinearEquiv.apply_symm_apply]
    exact (compEq K x x hx (v i)).symm
  rw [hη c hc x hx,hvec,ExteriorDerivativeResults.coordinateDerivative_evaluate_extension
    C k c hc w x hx U ho hu F hF he z]
  have hd : DifferentiableAt ℝ (fun t => e (F t)) (c x).val :=
    e.differentiableAt.comp _ ((hF.contDiffAt (ho.mem_nhds hu)).differentiableAt (by norm_num))
  let D : Fin (k+1) → V := fun i =>
    mfderiv M.model 𝓘(ℝ, V) (fun y => α y (fun j => Geometry.extend x (i.removeNth v j) y)) x (v i)
  change _ = L (∑ i : Fin (k+1), (-1 : ℝ)^i.val • D i)
  rw [extDeriv_apply hd, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_pow, Int.cast_neg, Int.cast_one]
  congr 1
  let X := fun j => Geometry.extend x (i.removeNth v j)
  let g := fun y => α y (fun j => X j y)
  have hg := (ha c.source c.open_source X (fun j => smoothExt x _)).contMDiffAt
    (c.open_source.mem_nhds hx)
  refine component_deriv L x g hg (fun t => e (F t) (i.removeNth z)) ?_ ?_ (v i)
  · exact hd.continuousAlternatingMap_apply (g := fun j _ => i.removeNth z j)
      (fun _ => differentiableAt_const _)
  · filter_upwards [c.open_source.mem_nhds hx,
      (continuous_subtype_val.continuousAt.comp (c.continuousAt hx)).preimage_mem_nhds
        (ho.mem_nhds hu)] with y hy hyU
    change e (F (c y).val) (i.removeNth z) = L (g y)
    rw [he ⟨y,hy⟩ hyU]
    rw [evaluateCoefficients C w c hc ⟨y,hy⟩ (i.removeNth z)]
    rw [hw]
    unfold g X
    congr 2
    funext j
    exact (congrArg (tangentEquiv M y).symm (extCoords K x y hy (i.removeNth v j))).trans
      (LinearEquiv.symm_apply_apply _ _)

end IndexGeometry.GEO12.Support.Integration

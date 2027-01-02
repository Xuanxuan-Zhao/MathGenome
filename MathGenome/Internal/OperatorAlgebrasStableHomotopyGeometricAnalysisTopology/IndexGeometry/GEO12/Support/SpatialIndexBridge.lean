import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SupportDistribution
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SpatialIndexBridge
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.IntrinsicIndexSupport
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Tangent.BoundaryCones
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.CurvatureTransport
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.GlobalGaussBonnetLocalization

noncomputable section
open SmoothManifolds.AtlasData SmoothManifolds.MaximalFlowData SmoothManifolds.TangentData
open SmoothManifolds.MapData SmoothManifolds.TensorData SmoothManifolds.DifferentialData
open P202.ConnectionData P202.LeviCivitaData P202.GeodesicData P202.ExponentialData
open P202.CompletenessData P202.CompleteExponentialData P202.CurvatureData P202.RicciData
open P202.Geometry P202.CurveConnectionData P202.MetricData
open Set Filter
open scoped Topology ContDiff
namespace IndexGeometry.GEO12.Support
namespace Spatial
open DistanceCutoff SupportDistribution
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {M : Manifold} {S : SmoothManifold M.dim .euclidean M}
  {m : P202.MetricData.RiemannianMetric S} {g : RiemannianMetric M}
  {C : Connection (tangentBundle S)}
  {E : ∀ x, TangentSpace S x ≃ₗ[ℝ] TangentSpace M.presentation x}
  (hi : IsLocalDiffeomorphism S M.presentation id)
  (he : ∀ x, IsDifferential S M.presentation id x (E x).toLinearMap)
  (hm : IsMetricPreserving m (Transport.metric g) id (fun x => (E x).toLinearMap))
  (hC : IsLeviCivita m C)

include hi he hm hC in
theorem ricci_transfer {T : CurvatureTensor S} (hT : RepresentsCurvature C T)
    (x : M) (v : TangentSpace S x) :
    P202.RicciData.ricci T x v v =
      Geometry.ricci g x ((Atlas.tangentEquiv M x).symm (E x v))
        ((Atlas.tangentEquiv M x).symm (E x v)) := by
  obtain ⟨R,hR,_⟩ := Transport.canonical_representative g
  rw [← Transport.ricci_eq g _ _ (Transport.pairing_eq g) (Transport.isLeviCivita g) R hR,
    LinearEquiv.apply_symm_apply]
  obtain ⟨b,_⟩ := RicciScalarBianchi.exists_orthonormal_basis m x
  rw [RicciScalarBianchi.ricci_basis T x b, RicciScalarBianchi.ricci_basis R x (b.map (E x))]
  apply Finset.sum_congr rfl
  intro i _
  have hr := P202.GlobalGaussBonnet.localIsometry_curvatureTensor id hi _ he _ _ hm
    _ _ hC (Transport.isLeviCivita g) T R hT hR x (b i) v v
  change E x _ = R.val x (E x (b i)) (E x v) (E x v) at hr
  rw [Module.Basis.map_apply, ← hr, Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]

include hi he in
theorem velocity {c : ℝ → M} {t : ℝ} {v : TangentSpace S (c t)}
    (hv : HasVelocityWithinAt S c univ t v) :
    P202.CurveData.HasVelocityAt M.presentation c t (E (c t) v) := by
  obtain ⟨hc,f,hf,hp,hd⟩ := hv
  have hv' : P202.CurveData.HasVelocityAt S c t v :=
    ⟨hc.continuousAt univ_mem,f,hf,hp,hasDerivWithinAt_univ.mp hd⟩
  exact PiecewiseCurves.HasVelocityAt.postcomp hi.1 hv' _ (he (c t))

-- Finite smooth field expansion as in CompleteLocalIsometry, allowing a
-- target presentation with corners.
include hi he hm hC in
theorem parallel {c : ℝ → M} {v : ∀ s, TangentSpace S (c s)} {t : ℝ}
    (hv : HasVelocityWithinAt S c univ t (v t))
    (hd : HasCovariantDerivativeAt C c v t 0) :
    HasCovariantDerivativeAt (Transport.connection g) c (fun s => E (c s) (v s)) t 0 := by
  obtain ⟨Z,hZ⟩ := ConnectionForms.section_evaluation_surjective (tangentBundle S) (c t) (v t)
  have hz : HasVelocityWithinAt S c univ t (Z.val (c t)) := hZ.symm ▸ hv
  obtain ⟨Z',hz'⟩ := LeviCivita.exists_related_germ id hi _ he Z (c t)
  have hv' : HasVelocityWithinAt M.presentation c univ t (Z'.val (c t)) := by
    change HasVelocityWithinAt M.presentation c univ t (Z'.val (id (c t)))
    rw [← hz'.self_of_nhds]
    obtain ⟨hc,f,hf,hp,h⟩ := velocity hi he hz
    exact ⟨hc.continuousWithinAt,f,hf,hp,h.hasDerivWithinAt⟩
  obtain ⟨a,b,Y,ha,hvY,hzero⟩ := InducedConnections.curve_derivative_representation C Z
    (mem_univ t) uniqueDiffWithinAt_univ hz hd
  choose Y' hY using fun i => LeviCivita.exists_related_germ id hi _ he (Y i) (c t)
  let K := Transport.connection g
  have hcov (i : Fin M.dim) : E (c t) ((C.cov Z (Y i)).val (c t)) =
      (K.cov Z' (Y' i)).val (c t) :=
    LeviCivita.connection_related_at TorsionAndMetric.torsion_apply id hi _ he _ _ hm C K
      hC (Transport.isLeviCivita g) Z (Y i) Z' (Y' i) (c t) hz' (hY i)
  have hy (i) : ∀ᶠ x in 𝓝 (c t), E x ((Y i).val x) = (Y' i).val x := hY i
  have hs := InducedConnections.curve_derivative_sum K Z' (mem_univ t)
    uniqueDiffWithinAt_univ hv' Finset.univ
    (fun i s => a i s • (Y' i).val (c s))
    (fun i => b i • (Y' i).val (c t) + a i t • (K.cov Z' (Y' i)).val (c t))
    (fun i _ => CurveCovariantDerivative.derivative_smul K
      (CurveCovariantDerivative.derivative_section_field K (Y' i) Z' (mem_univ t) hv') (ha i))
  have h := congrArg (E (c t)) hzero
  simp only [map_zero,map_sum,map_add,map_smul,fun i => (hy i).self_of_nhds,hcov] at h
  rw [← h] at hs
  apply InducedConnections.curve_derivative_congr K (mem_univ t) hs
  filter_upwards [hvY,hv.1 (Filter.eventually_all.mpr hy)] with s hs' heq
  rw [hs',map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,heq i]

open AtlasComparison
theorem chart_open (hb : M.model.boundary M = ∅) (p : M) :
    IsOpen (Sobolev.chart p).target := by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  let x := (Sobolev.chart p).symm y
  have hx : x ∈ (Sobolev.chart p).source := (Sobolev.chart p).map_target hy
  have hi : M.model.IsInteriorPoint x := by
    change x ∈ M.model.interior M
    rw [← M.model.compl_boundary, hb, compl_empty]
    exact mem_univ x
  have h : Sobolev.chart p x ∈ interior (Sobolev.chart p).target :=
    (M.model.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
      (chart_mem_atlas _ p) (by simpa [Sobolev.chart] using hx)).mp hi
  rw [show Sobolev.chart p x = y from (Sobolev.chart p).right_inv hy] at h
  exact mem_interior_iff_mem_nhds.mp h

variable {p : M} {z : Space M.dim} {G : ℝ → RiemannianMetric M}
abbrev point (p : M) (z : Space M.dim) := (Sobolev.chart p).symm z.2

theorem in_base (hz : z.2 ∈ (Sobolev.chart p).target) :
    point p z ∈ (tangentBundle M.presentation).baseSet (Transport.index p) := by
  rw [Transport.base]
  simpa [Atlas.chart,Sobolev.chart,point] using (Sobolev.chart p).map_target hz

theorem mat_eq (G : ℝ → RiemannianMetric M) (hz : z.2 ∈ (Sobolev.chart p).target) :
    matrix G p z = metricMatrix (Transport.metric (G (time z))) (Transport.index p) (point p z) := by
  have hx := in_base hz
  rw [Transport.base] at hx
  ext i j
  unfold metricMatrix
  rw [← Transport.frame_eq p _ hx, ← Transport.frame_eq p _ hx]
  exact (Transport.pairing_eq _ _ _ _).symm

theorem metric_dx (hb : M.model.boundary M = ∅) (G : ℝ → RiemannianMetric M)
    (hz : z.2 ∈ (Sobolev.chart p).target) (i j k : Fin M.dim) :
    scalarDerivative M.presentation
      (fun y => metricMatrix (Transport.metric (G (time z))) (Transport.index p) y i j)
      (point p z) (coordinateVector (Transport.index p) k (point p z)) =
    dx (fun y => matrix G p (z.1,y) i j) z.2 k := by
  let x := point p z
  let c := Transport.index p
  let m' := Transport.metric (G (time z))
  let f := fun y => metricMatrix m' c y i j
  have hx : x ∈ (tangentBundle M.presentation).baseSet c := in_base hz
  have hxc : x ∈ c.val.source := (tangentRealization M.presentation).baseSet c ▸ hx
  have hsm : SmoothManifolds.PartitionData.ScalarContDiffAt (⊤ : ℕ∞)
      M.presentation.smoothStructure.val f x :=
    (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mpr (m'.smooth c i j x hx)
  obtain ⟨U,hU,hu,F,hF,hf⟩ := ((SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp hsm).2
    c.val c.property hxc
  have hrep : SmoothManifolds.GermChartExtension M.presentation x c.val
      (scalarGerm M.presentation f x) F := by
    refine ⟨⟨U,hU,hu,hF⟩,?_⟩
    simp only [scalarGerm,dite_eq_left hsm]
    exact Filter.Germ.coe_eq.mpr hf
  have hv : SmoothManifolds.coordinateDerivationEquiv M.presentation x c.val c.property hxc
      (coordinateVector c k x) = Pi.single k 1 := by
    rw [← SmoothManifolds.chartCoordinates_eq _ _ _ _ _ _
      ((tangentStructure M.presentation).fiberCoordinates.isCoordinates c.val c.property x hxc),
      ← (tangentRealization M.presentation).coordinates c x hxc]
    let D := (tangentBundle M.presentation).fiberCoordinates c x hx
    change D (coordinateVector c k x) = _
    have h : coordinateVector c k x = D.symm (Pi.single k 1) :=
      ((tangentBundle M.presentation).fiberCoordinates_symm_apply c x hx _).symm
    rw [h,LinearEquiv.apply_symm_apply]
  have he : (fun y => matrix G p (z.1,y) i j) =ᶠ[𝓝 z.2] F := by
    have ht := (chart_open hb p).mem_nhds hz
    have hc : ContinuousAt (Sobolev.chart p).symm z.2 :=
      (continuousOn_extChartAt_symm p).continuousAt ht
    filter_upwards [ht,hf.comp_tendsto hc] with y hy he
    rw [mat_eq G (z := (z.1,y)) hy]
    change f ((Sobolev.chart p).symm y) = _
    refine he.symm.trans (congrArg F ?_)
    exact (extValue M p _).symm.trans ((Sobolev.chart p).right_inv hy)
  change (coordinateVector c k x).val (scalarGerm M.presentation f x) = _
  rw [SmoothManifolds.derivation_coordinate_formula _ _ _ c.property hxc _ _ _ hrep]
  unfold dx
  rw [he.fderiv_eq]
  have hxx : (c.val x).val = z.2 :=
    (extValue M p x).symm.trans ((Sobolev.chart p).right_inv hz)
  change (∑ i, SmoothManifolds.coordinateDerivationEquiv M.presentation x c.val c.property hxc
    (coordinateVector c k x) i * fderiv ℝ F (c.val x).val (Pi.single i 1)) = _
  rw [hv,hxx]
  simp [Pi.single_apply,e]

theorem gamma_eq (hb : M.model.boundary M = ∅) (G : ℝ → RiemannianMetric M)
    (hz : z.2 ∈ (Sobolev.chart p).target) (k i j : Fin M.dim) :
    christoffel (Transport.connection (G (time z))) (Transport.index p)
      ⟨point p z,in_base hz⟩ k i j = gamma (matrix G p) z k i j := by
  rw [Transport.symbols _ _ _ (Transport.pairing_eq _) (Transport.isLeviCivita _)]
  unfold gamma
  dsimp only
  simp only [metric_dx hb G hz, ← mat_eq G hz]
  ring

abbrev frame (p : M) := SmoothManifolds.ConstantRankBundles.trivializationFrame
  (tangentBundle M.presentation) (Transport.index p)

abbrev componentsAt (hz : z.2 ∈ (Sobolev.chart p).target) :=
  ((frame p).basis ⟨point p z,in_base hz⟩).equivFun

theorem coeff_velocity (p : M) (c : ℝ → M) (v : ∀ s, TangentSpace M.presentation (c s))
    {t : ℝ} (hv : P202.CurveData.HasVelocityAt M.presentation c t (v t))
    (hp : c t ∈ (tangentBundle M.presentation).baseSet (Transport.index p)) :
    HasDerivAt (fun s => Sobolev.chart p (c s)) (coefficientsAlong (frame p) c v t) t := by
  rw [CurveCovariantDerivative.coefficientsAlong_of_mem _ _ _ _ hp,
    LeviCivita.trivializationFrame_coordinates]
  have hx : c t ∈ (Atlas.chart M p).source := by rwa [Transport.base] at hp
  have hd := PiecewiseCurves.hasVelocityAt_coordinates hv (Atlas.chart M p)
    (Transport.index p).property hx
  erw [← (tangentRealization M.presentation).coordinates (Transport.index p) (c t) hx] at hd
  exact hd.congr_of_eventuallyEq (Eventually.of_forall fun s => extValue M p (c s))

theorem coeff_acceleration (hb : M.model.boundary M = ∅) (G : ℝ → RiemannianMetric M)
    (hz : z.2 ∈ (Sobolev.chart p).target) (v : TangentSpace M.presentation (point p z)) :
    - (connectionMatrix (Transport.connection (G (time z))) (frame p)
        ⟨point p z,in_base hz⟩ v).mulVec (componentsAt hz v) =
      acceleration (matrix G p) z (componentsAt hz v) := by
  let q := (⟨point p z,in_base hz⟩ :
    (tangentBundle M.presentation).baseSet (Transport.index p))
  let K := Transport.connection (G (time z))
  have hlin (k j : Fin M.dim) : connectionForm K (frame p) q k j v =
      ∑ i, componentsAt hz v i * gamma (matrix G p) z k i j := by
    conv_lhs => rw [← ((frame p).basis q).sum_equivFun v]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, ← gamma_eq hb G hz]
    change _ = componentsAt hz v i * connectionForm K (frame p) q k j
      (coordinateVector (Transport.index p) i (point p z))
    have h : coordinateVector (Transport.index p) i (point p z) = (frame p).basis q i := by
      change _ = ((tangentBundle M.presentation).fiberCoordinates (Transport.index p)
        q.val q.property).symm ((Pi.basisFun ℝ (Fin M.dim)) i)
      rw [Pi.basisFun_apply]
      rfl
    rw [h]
    rfl
  funext k
  change -((connectionMatrix K (frame p) q v).mulVec (componentsAt hz v) k) = _
  simp only [acceleration,Matrix.mulVec,dotProduct,connectionMatrix,hlin,Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem coeff_second (hb : M.model.boundary M = ∅) (G : ℝ → RiemannianMetric M)
    (hz : z.2 ∈ (Sobolev.chart p).target) (c : ℝ → M)
    (v : ∀ s, TangentSpace M.presentation (c s)) (hx : c 0 = point p z)
    (hv : P202.CurveData.HasVelocityAt M.presentation c 0 (v 0))
    (hd : HasCovariantDerivativeAt (Transport.connection (G (time z))) c v 0 0) :
    let w := coefficientsAlong (frame p) c v
    HasDerivAt w (acceleration (matrix G p) z (w 0)) 0 := by
  let K := Transport.connection (G (time z))
  have hp : c 0 ∈ (tangentBundle M.presentation).baseSet (Transport.index p) :=
    hx.symm ▸ in_base hz
  obtain ⟨a,ha⟩ := CurveCovariantDerivative.exists_coefficients_deriv K (mem_univ 0) hd (frame p) hp
  have hv' : HasVelocityWithinAt M.presentation c univ 0 (v 0) := by
    obtain ⟨hc,f,hf,hx',h⟩ := hv
    exact ⟨hc.continuousWithinAt,f,hf,hx',h.hasDerivWithinAt⟩
  have he := CurveCovariantDerivative.local_formula K (mem_univ 0) uniqueDiffWithinAt_univ
    hd (frame p) hp hv' ha
  have he' := congrArg ((frame p).basis ⟨c 0,hp⟩).equivFun he
  simp only [map_zero,frameDerivative,LinearEquiv.apply_symm_apply] at he'
  rw [hasDerivWithinAt_univ] at ha
  rw [eq_neg_of_add_eq_zero_left he'.symm] at ha
  have H (x : M) (h : x = point p z) (hp' : x ∈ (tangentBundle M.presentation).baseSet
      (Transport.index p)) (u : TangentSpace M.presentation x) :
      let w := ((frame p).basis ⟨x,hp'⟩).equivFun u;
      - (connectionMatrix K (frame p) ⟨x,hp'⟩ u).mulVec w = acceleration (matrix G p) z w := by
    subst x
    exact coeff_acceleration hb G hz u
  dsimp only
  rw [CurveCovariantDerivative.coefficientsAlong_of_mem _ _ _ _ hp, ← H _ hx hp]
  rwa [CurveCovariantDerivative.coefficientsAlong_of_mem _ _ _ _ hp] at ha

theorem smooth_chart (hb : M.model.boundary M = ∅)
    (hj : IsSmoothMap M.presentation S id) (hz : z.2 ∈ (Sobolev.chart p).target)
    {h : M → ℝ} (hh : SmoothManifolds.FrameData.VectorSmoothAt S.smoothStructure.val h
      (point p z)) : ContDiffAt ℝ ∞ (h ∘ (Sobolev.chart p).symm) z.2 := by
  let x := point p z
  have hx : x ∈ (Atlas.chart M p).source := by
    have hh' := in_base hz
    rwa [Transport.base] at hh'
  obtain ⟨c,hc,hx'⟩ := S.smoothStructure.property.1.1 x
  obtain ⟨U,ho,hu,F,hF,hf⟩ := (hj x).2 (Atlas.chart M p) (Transport.index p).property c hc hx hx'
  obtain ⟨W,hw,hxw,H,hH,he⟩ := hh.2 c hc hx'
  have hxx : (Atlas.chart M p x).val = z.2 :=
    (extValue M p x).symm.trans ((Sobolev.chart p).right_inv hz)
  have hd : ContDiffAt ℝ ∞ F z.2 := hF.contDiffAt (ho.mem_nhds (hxx ▸ hu))
  have hfx : F z.2 = (c x).val := by rw [← hxx]; exact hf.self_of_nhds
  apply ((hH.contDiffAt (hw.mem_nhds (hfx.symm ▸ hxw))).comp z.2 hd).congr_of_eventuallyEq
  have ht := (chart_open hb p).mem_nhds hz
  have hy : ContinuousAt (Sobolev.chart p).symm z.2 :=
    (continuousOn_extChartAt_symm p).continuousAt ht
  filter_upwards [ht,hf.comp_tendsto hy,he.comp_tendsto hy] with y hyt hf' he'
  refine he'.symm.trans (congrArg H ?_)
  refine hf'.symm.trans (congrArg F ?_)
  exact (extValue M p _).symm.trans ((Sobolev.chart p).right_inv hyt)

open scoped Matrix
theorem moments (G : ℝ → RiemannianMetric M) (hz : z.2 ∈ (Sobolev.chart p).target)
    (B : Module.Basis (Fin M.dim) ℝ (TangentSpace M.presentation (point p z)))
    (hB : IsOrthonormalBasis (Transport.metric (G (time z))) (point p z) B)
    (i j : Fin M.dim) :
    ∑ k, componentsAt hz (B k) i * componentsAt hz (B k) j = (matrix G p z)⁻¹ i j := by
  let m' := Transport.metric (G (time z))
  let x := point p z
  let c := Transport.index p
  let D := componentsAt hz
  have h (l) : (∑ k, D (B k) i * P202.MetricData.pairing m' x (B k) (coordinateVector c l x)) =
      if i = l then 1 else 0 := by
    have H := congrArg (fun u => D u i) (B.sum_repr (coordinateVector c l x))
    simp only [map_sum,Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul] at H
    refine Eq.trans ?_ (H.trans ?_)
    · apply Finset.sum_congr rfl
      intro k _
      rw [mul_comm, RicciScalarBianchi.orthonormal_repr _ _ B hB]
    have hD : D (coordinateVector c l x) = Pi.single l 1 := by
      unfold D componentsAt
      rw [LeviCivita.trivializationFrame_coordinates]
      let L := (tangentBundle M.presentation).fiberCoordinates c x (in_base hz)
      change L (coordinateVector c l x) = _
      have hc : coordinateVector c l x = L.symm (Pi.single l 1) :=
        ((tangentBundle M.presentation).fiberCoordinates_symm_apply c x (in_base hz) _).symm
      rw [hc,LinearEquiv.apply_symm_apply]
    rw [hD,Pi.single_apply]
  have hj (k) : D (B k) j = ∑ l, (matrix G p z)⁻¹ j l *
      P202.MetricData.pairing m' x (B k) (coordinateVector c l x) := by
    rw [mat_eq G hz]
    unfold D componentsAt
    rw [LeviCivita.trivializationFrame_coordinates]
    exact LeviCivita.coordinates_from_metric m' c x (in_base hz) (B k) j
  have hs : (matrix G p z)ᵀ = matrix G p z := by
    ext r s
    exact (G (time z)).symm _ _ _
  change ∑ k, D (B k) i * D (B k) j = _
  simp_rw [hj,Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ l, (matrix G p z)⁻¹ j l * (if i = l then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro l _
      rw [← h l,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = (matrix G p z)⁻¹ j i := by simp
    _ = _ := by
      change ((matrix G p z)⁻¹)ᵀ i j = _
      rw [Matrix.transpose_nonsing_inv,hs]

variable {F : CurveFamily (Phase S)}

include hi he hC in
theorem radial (hb : M.model.boundary M = ∅) (G : ℝ → RiemannianMetric M)
    (hz : z.2 ∈ (Sobolev.chart p).target)
    (hmet : IsMetricPreserving m (Transport.metric (G (time z))) id (fun x => (E x).toLinearMap))
    (hF : P202.GeodesicData.IsMaximalFamily S C F)
    (h : M → ℝ) (hh : ContDiffAt ℝ ∞ (h ∘ (Sobolev.chart p).symm) z.2)
    (u : TangentSpace S (point p z)) :
    deriv (deriv (fun r : ℝ => h (fiberExponential F (point p z) (r • u)))) 0 =
    directionalHess (matrix G p) (h ∘ (Sobolev.chart p).symm) z
      (componentsAt hz (E (point p z) u)) := by
  let x := point p z
  let a : Phase S := ⟨x,u⟩
  let q := F.curve a
  let c := fun s => (q s).1
  let v := fun s => E (c s) (q s).2
  let w := coefficientsAlong (frame p) c v
  let y := fun s => Sobolev.chart p (c s)
  let f := h ∘ (Sobolev.chart p).symm
  have h0 : q 0 = a := (hF a).2.1
  have hx : c 0 = x := congrArg Sigma.fst h0
  have hy : y 0 = z.2 := (congrArg (Sobolev.chart p) hx).trans ((Sobolev.chart p).right_inv hz)
  have hJ := (F.interval a).isOpen.mem_nhds (hF a).1
  have hg := (hF a).2.2.1
  have hv (s) (hs : s ∈ (F.interval a).carrier) :
      P202.CurveData.HasVelocityAt M.presentation c s (v s) :=
    velocity hi he (hg s hs).1
  have hc : ContinuousAt c 0 := (hv 0 (hF a).1).1
  have hs : ∀ᶠ s in 𝓝 0, c s ∈ (Sobolev.chart p).source :=
    hc.preimage_mem_nhds ((isOpen_extChartAt_source p).mem_nhds
      (hx.symm ▸ (Sobolev.chart p).map_target hz))
  have hd : ∀ᶠ s in 𝓝 0, HasDerivAt y (w s) s := by
    filter_upwards [hJ,hs] with s hjs hs'
    apply coeff_velocity p c v (hv s hjs)
    rw [Transport.base]
    simpa [Sobolev.chart,Atlas.chart] using hs'
  have hwd : HasDerivAt w (acceleration (matrix G p) z (w 0)) 0 :=
    coeff_second hb G hz c v hx (hv 0 (hF a).1)
      (parallel hi he hmet hC (hg 0 (hF a).1).1 (hg 0 (hF a).1).2)
  have hw : w 0 = componentsAt hz (E x u) := by
    have hp : c 0 ∈ (tangentBundle M.presentation).baseSet (Transport.index p) :=
      hx.symm ▸ in_base hz
    unfold w
    rw [CurveCovariantDerivative.coefficientsAlong_of_mem _ _ _ _ hp]
    have H (b : Phase S) (hb : b = a) (hp : b.1 ∈ (tangentBundle M.presentation).baseSet
        (Transport.index p)) : ((frame p).basis ⟨b.1,hp⟩).equivFun (E b.1 b.2) =
          componentsAt hz (E x u) := by subst b; rfl
    exact H _ h0 hp
  have hf : ∀ᶠ s in 𝓝 0, ContDiffAt ℝ 2 f (y s) := by
    apply hd.self_of_nhds.continuousAt.eventually
    rw [hy]
    exact (hh.of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)
  have heq : (fun r : ℝ => h (fiberExponential F x (r • u))) =ᶠ[𝓝 0] f ∘ y := by
    filter_upwards [hJ,hs] with r hr hs'
    rw [(ExponentialNormalCoordinates.radial_identity S C F hF x u r hr).2]
    exact congrArg h ((Sobolev.chart p).left_inv hs').symm
  rw [heq.deriv.deriv_eq]
  have H := (along_second hd hwd hf).deriv
  rw [hy,hw] at H
  exact H

include hi he hC in
theorem trace (hb : M.model.boundary M = ∅) (G : ℝ → RiemannianMetric M)
    (hz : z.2 ∈ (Sobolev.chart p).target)
    (hmet : IsMetricPreserving m (Transport.metric (G (time z))) id (fun x => (E x).toLinearMap))
    (hF : P202.GeodesicData.IsMaximalFamily S C F)
    (h : M → ℝ) (hh : ContDiffAt ℝ ∞ (h ∘ (Sobolev.chart p).symm) z.2)
    (B : Module.Basis (Fin M.dim) ℝ (TangentSpace S (point p z)))
    (hB : IsOrthonormalBasis m (point p z) B) :
    traceHess (matrix G p) (h ∘ (Sobolev.chart p).symm) z =
    ∑ i, deriv (deriv (fun r : ℝ => h (fiberExponential F (point p z) (r • B i)))) 0 := by
  let A := B.map (E (point p z))
  have ha : IsOrthonormalBasis (Transport.metric (G (time z))) (point p z) A := by
    intro i j
    simp only [A,Module.Basis.map_apply]
    exact (hmet _ _ _).trans (hB i j)
  simp_rw [radial hi he hC hb G hz hmet hF h hh, directional_expansion]
  symm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_mul,← moments G hz A ha i j]
  simp only [A,Module.Basis.map_apply,hessEntry]

end Spatial

open Spatial DistanceCutoff SupportDistribution
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

theorem spatialIndexBridge : Specs.IndexGeometry.GEO12.Support.SpatialIndexBridge.statement := by
  intro M inst hb G d q p z hz hd r l a ha hal
  obtain ⟨S,m,E,hj,hi,he,hm,hc,hdist⟩ := hd
  have hi' : IsLocalDiffeomorphism S M.presentation id :=
    ⟨hi,fun x => ⟨id,hj x,rfl,EventuallyEq.rfl,EventuallyEq.rfl⟩⟩
  have hmet : IsMetricPreserving m (Transport.metric (G (time z))) id
      (fun x => (E x).toLinearMap) := fun x v w => (hm x v w).symm
  obtain ⟨C,hC,_⟩ := Geo0701.C0103.exists_unique m
  obtain ⟨T,hT,_⟩ := Geo0701.C0201.curvature_and_commutators.2.1 C
  obtain ⟨F,hF⟩ := Geo0701.C0105.family_exists S C
  have hl : lengthDistance m q (point p z) = l := by
    change _ = d (time z) q (point p z)
    rw [hdist]
  obtain ⟨J,u,hu,hs,hq,hx,hunit,h,hh,hhx,hupper,hindex⟩ :=
    intrinsicIndexSupport S m hc C hC T hT F hF q (point p z) l a hl ha hal
  let γ₀ := CompleteExponentialMinimizers.geodesicRepresentative C J u hu
    (ha.le.trans hal) hs
  let γ := PiecewiseCurves.postcompose id hi γ₀
  have hv (s : ℝ) (h : s ∈ Icc 0 l) :
      P202.CurveData.velocity M.presentation γ s = E (u s).1 (u s).2 :=
    PiecewiseCurves.velocity_eq (velocity hi' he (hu s (hs h)).1)
  refine ⟨γ,hq,hx,?_,?_⟩
  · intro s h
    change P202.CurveData.speed (Transport.metric (G (time z))) γ s = 1
    unfold P202.CurveData.speed
    rw [hv s h]
    have H := hunit s (hs h)
    unfold tangentNorm at H
    rw [hm] at H
    exact H
  intro R
  have hr (s : ℝ) (hs' : s ∈ Icc 0 l) :
      P202.RicciData.ricci T (u s).1 (u s).2 (u s).2 = R s := by
    unfold R
    rw [hv s hs']
    exact ricci_transfer hi' he hmet hC hT (u s).1 (u s).2
  have hf := smooth_chart hb hj hz hh
  refine ⟨h ∘ (Sobolev.chart p).symm,⟨hhx,?_⟩,hf,?_⟩
  · have hy : ContinuousAt (Sobolev.chart p).symm z.2 :=
      (continuousOn_extChartAt_symm p).continuousAt ((chart_open hb p).mem_nhds hz)
    filter_upwards [hy.eventually hupper] with y hy'
    change d (time z) q ((Sobolev.chart p).symm y) ≤ _
    rw [hdist]
    exact hy'
  obtain ⟨B,hB⟩ := RicciScalarBianchi.exists_orthonormal_basis m (point p z)
  rw [Spatial.trace hi' he hC hb G hz hmet hF h hf B hB]
  refine (hindex B hB).trans_eq (congrArg₂ (· + ·) ?_ ?_)
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le ha.le]
    intro s hs'
    exact congrArg (fun t => (M.dim:ℝ)/a^2 - (s/a)^2 * t)
      (hr s ⟨hs'.1,hs'.2.trans hal⟩)
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le hal]
    intro s hs'
    exact congrArg Neg.neg (hr s ⟨ha.le.trans hs'.1,hs'.2⟩)

end IndexGeometry.GEO12.Support

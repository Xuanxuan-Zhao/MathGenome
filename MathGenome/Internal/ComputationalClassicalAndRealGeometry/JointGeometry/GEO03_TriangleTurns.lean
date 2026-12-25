import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_TriangleTurns
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_TriangleRegion
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.MetricBoundaryTurning
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.GlobalGaussBonnetLocalization
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.GeodesicIVP
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Filter
open scoped Topology ContDiff
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
open SmoothManifolds.BundleData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.GeodesicData
open P202.CurveConnectionData P202.SurfaceBoundaryData
open P202Specs.PlanarRegionTopology P202Specs.PlaneTurning P202Specs.MetricBoundaryTurning
open P202Specs.ChartRegionStokes (PositiveChart chartTarget modelPoint)
open P202.MetricBoundaryTurning (arc_mem_trace chartVector_neg chartPoint_continuousAt
  isOpen_chartTarget geodesicIntegrand_eq_pairing)

namespace JointGeometry.Triangle

open private edge area det_edges side_one side_deriv from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_TriangleRegion

universe u
variable {M : Type u} [TopologicalSpace M] {S : SmoothManifold 2 .euclidean M}

private theorem chartVector_area_pos (g : RiemannianMetric S)
    (o : SmoothManifolds.OrientationData.Orientation S)
    (c : ModelChart 2 .euclidean M) (hc : c ∈ S.smoothStructure.val)
    (hpos : PositiveChart (P202.VolumeData.cotangentBundle S) o c hc)
    (x u v : Plane) (hx : x ∈ chartTarget c) (hd : 0 < det u v) :
    0 < orientedArea g o (chartPoint c x) (chartVector c hc x u) (chartVector c hc x v) := by
  have hx' : modelPoint x ∈ c.target := hx
  let p : c.source := ⟨chartPoint c x, c.map_target hx⟩
  let K := (tangentStructure S).fiberCoordinates.equiv c hc p.val p.property
  let b := (Pi.basisFun ℝ (Fin 2)).map K.symm
  let W := exteriorPower.ιMulti ℝ 2 b
  let X := chartVector c hc x u
  let Y := chartVector c hc x v
  have hW : SmoothManifolds.OrientationData.IsPositive (o.val p.val) W := hpos p
  have hX : K X = (fun i => u i) := by
    simp only [X, chartVector, dite_eq_left hx']
    exact K.apply_symm_apply _
  have hY : K Y = (fun i => v i) := by
    simp only [Y, chartVector, dite_eq_left hx']
    exact K.apply_symm_apply _
  have hdet : b.det ![X, Y] = det u v := by
    dsimp only [b]
    rw [Module.Basis.det_map, Pi.basisFun_det_apply, Matrix.det_fin_two]
    simp only [LinearEquiv.symm_symm, Matrix.of_apply, Function.comp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hX, hY]
    rfl
  apply (P202.Geometry.SurfaceBoundaryGeometry.orientation_bridge g p.val o X Y).mp
  change SmoothManifolds.OrientationData.IsPositive (o.val p.val)
    (exteriorPower.ιMulti ℝ 2 ![X, Y])
  rw [SmoothManifolds.MetricVolumeResults.wedge_basis_expansion b, hdet]
  rw [← hW.2]
  exact (SmoothManifolds.OrientationResults.positive_iff_pos_smul W hW.1 _).mpr
    ⟨_, hd, rfl⟩

private def signedTangentAngle (g : RiemannianMetric S)
    (o : SmoothManifolds.OrientationData.Orientation S) (c : ModelChart 2 .euclidean M)
    (hc : c ∈ S.smoothStructure.val) (x u v : Plane) : ℝ := by
  let p := chartPoint c x
  letI := (metricCore g p).toNormedAddCommGroup
  letI := InnerProductSpace.ofCore (metricCore g p).toCore
  letI := (SmoothManifolds.tangent_dimension S p).1
  letI : Fact (Module.finrank ℝ (TangentSpace S p) = 2) :=
    ⟨(SmoothManifolds.tangent_dimension S p).2⟩
  exact ((planeOrientation g o p).oangle (chartVector c hc x u) (chartVector c hc x v)).toReal

private theorem cast_finRotate {n m : ℕ} (h : n = m) (j : Fin n) :
    (finRotate n j).cast h = finRotate m (j.cast h) := by
  subst m
  rfl

theorem triangleCornerAngle : Expected.triangleCornerAngle.{u} := by
  intro M _ S g o c hc hcpos v hv q hq A hA hArc j
  dsimp only
  have hvel (l : Fin A.count) (t : ℝ) : velocity A l t = edge v (l.cast hA) := by
    unfold velocity
    rw [hArc l]
    exact (side_deriv v (l.cast hA) t).deriv
  have hp : A.arc j 1 = v (finRotate 3 (j.cast hA)) := by
    rw [hArc j, side_one]
  let i := j.cast hA
  let k := finRotate 3 i
  have hx : v k ∈ chartTarget c := hp ▸ hq (arc_mem_trace A j (by simp))
  have ha := chartVector_area_pos g o c hc hcpos (v k) (edge v i) (edge v k) hx (by
    rw [det_edges]
    exact hv)
  let p := chartPoint c (v k)
  let _ := (metricCore g p).toNormedAddCommGroup
  let _ := InnerProductSpace.ofCore (metricCore g p).toCore
  let _ := (SmoothManifolds.tangent_dimension S p).1
  let _ : Fact (Module.finrank ℝ (TangentSpace S p) = 2) :=
    ⟨(SmoothManifolds.tangent_dimension S p).2⟩
  let X := chartVector c hc (v k) (edge v i)
  let Y := chartVector c hc (v k) (edge v k)
  let O := planeOrientation g o p
  have harea : 0 < O.areaForm X Y := ha
  change signedTangentAngle g o c hc (A.arc j 1) (velocity A j 1)
    (velocity A (finRotate A.count j) 0) = _
  rw [hp, hvel, hvel, cast_finRotate]
  unfold signedTangentAngle tangentRayAngle
  change (O.oangle X Y).toReal =
    Real.pi - InnerProductGeometry.angle (chartVector c hc (v k) (v i - v k)) Y
  have he : v i - v k = -edge v i := by simp [edge, k, neg_sub]
  rw [he, chartVector_neg c hc _ hx]
  change (O.oangle X Y).toReal = Real.pi - InnerProductGeometry.angle (-X) Y
  have hX : X ≠ 0 := by intro h; simp [h] at harea
  have hY : Y ≠ 0 := by intro h; simp [h] at harea
  have hturn := P202.GlobalGaussBonnet.oangle_toReal_mem_Ioo_of_areaForm_pos O harea
  rw [InnerProductGeometry.angle_neg_left, O.angle_eq_abs_oangle_toReal hX hY,
    abs_of_pos hturn.1, sub_sub_cancel]

private theorem chartArc_hasVelocity {q : RegularJordanCurve}
    (c : ModelChart 2 .euclidean M) (hc : c ∈ S.smoothStructure.val)
    (A : ArcPresentation q) (j : Fin A.count) {s : ℝ}
    (hx : A.arc j s ∈ chartTarget c) (hA : DifferentiableAt ℝ (A.arc j) s) :
    HasVelocityWithinAt S (surfaceArc c A j) univ s (arcVelocity c hc A j s) := by
  have hx' : modelPoint (A.arc j s) ∈ c.target := hx
  refine ⟨((chartPoint_continuousAt c hx).comp hA.continuousAt).continuousWithinAt,
    c, hc, c.map_target hx, ?_⟩
  have hd := (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap.hasFDerivAt
    |>.comp_hasDerivAt s hA.hasDerivAt
  have he : (fun r => (c (surfaceArc c A j r)).val) =ᶠ[𝓝 s]
      (fun r => EuclideanSpace.equiv (Fin 2) ℝ (A.arc j r)) := by
    filter_upwards [hA.continuousAt.eventually ((isOpen_chartTarget c).mem_nhds hx)] with r hr
    exact congrArg Subtype.val (c.right_inv hr)
  have hvel : (tangentStructure S).fiberCoordinates.equiv c hc
      (surfaceArc c A j s) (c.map_target hx) (arcVelocity c hc A j s) =
      EuclideanSpace.equiv (Fin 2) ℝ (deriv (A.arc j) s) := by
    simp only [arcVelocity, chartVector, dite_eq_left hx', surfaceArc]
    exact ((tangentStructure S).fiberCoordinates.equiv c hc (chartPoint c (A.arc j s))
      (c.map_target hx')).apply_symm_apply _
  rw [hvel]
  exact (hd.congr_of_eventuallyEq he).hasDerivWithinAt

private theorem tangentZero_heq {p q : M} (h : p = q) :
    HEq (0 : TangentSpace S p) (0 : TangentSpace S q) := by
  subst q
  rfl

theorem geodesicIntegrand_eq_zero : Expected.geodesicIntegrand_eq_zero.{u} := by
  intro M _ S g C hC o c hc q hq A j t ht I γ hγ φ hφ hreg hI hcurve
  let d : ℝ → M := fun r => (γ r).1
  let V : (r : ℝ) → TangentSpace S (d r) := fun r => (γ r).2
  let U := unitTangent g (surfaceArc c A j) (arcVelocity c hc A j)
  let b := (tangentNorm g (d (φ t)) (V (φ t)))⁻¹
  have hpull := P202.Geometry.CurveCovariantDerivative.ordinary_reparam C
    (φ := φ) (hγ (φ t) hI).2 (hφ.differentiableAt (by simp)).hasDerivAt
  have hD (r : ℝ) :
      HasCovariantDerivativeAt C (d ∘ φ) (fun s => r • V (φ s)) t 0 := by
    simpa only [smul_zero] using
      P202.Geometry.CurveCovariantDerivative.derivative_const_smul C hpull r
  have hφI : ∀ᶠ s in 𝓝 t, φ s ∈ I.carrier :=
    hφ.continuousAt.eventually (I.isOpen.mem_nhds hI)
  obtain ⟨δ, hδ, hsm⟩ := A.smooth j
  have htδ : t ∈ Ioo (-δ) (1 + δ) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hvel : ∀ᶠ s in 𝓝 t, HasVelocityWithinAt S (surfaceArc c A j)
      univ s (arcVelocity c hc A j s) := by
    filter_upwards [isOpen_Ioo.mem_nhds htδ,
      P202.MetricBoundaryTurning.arc_eventually_chartTarget c hq A j ht] with s hs hx
    exact chartArc_hasVelocity c hc A j hx
      ((hsm.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by simp))
  have heqV : ∀ᶠ s in 𝓝 t, HEq (deriv φ s • V (φ s)) (arcVelocity c hc A j s) := by
    filter_upwards [hφ.eventually (by simp), hφI, hcurve.eventuallyEq_nhds, hvel]
      with s hs hsI hsCurve hsVel
    have hv := P202.Geometry.CurveCovariantDerivative.velocity_reparam
      (φ := φ) (I := univ) (hγ (φ s) hsI).1
      (hs.differentiableAt (by simp)).hasDerivAt.hasDerivWithinAt (mapsTo_univ _ _)
    have hv' := P202.Geometry.PiecewiseCurves.HasVelocityAt.congr
      (P202.Geometry.CurveCovariantDerivative.ordinary_velocity_iff.mp hv) hsCurve
    have he := P202.Geometry.CurveCovariantDerivative.velocity_unique (mem_univ s)
      uniqueDiffWithinAt_univ
      (P202.Geometry.CurveCovariantDerivative.ordinary_velocity_iff.mpr hv') hsVel
    exact ((cast_heq _ _).symm).trans (heq_of_eq he)
  have hnorm : ∀ᶠ s in 𝓝 t, HEq
      (unitTangent g (d ∘ φ) (fun r => deriv φ r • V (φ r)) s) (U s) := by
    filter_upwards [hcurve, heqV] with s hs hv
    exact P202.GlobalGaussBonnet.normalizedVector_heq g hs hv
  have hdφ : ContinuousAt (deriv φ) t :=
    (hφ.derivWithin (m := 0) (by norm_num)).continuousAt
  have hconst : ∀ᶠ s in 𝓝 t, unitTangent g d V (φ s) = b • V (φ s) := by
    filter_upwards [hφI] with s hs
    unfold unitTangent b
    rw [P202.Geometry.GeodesicIVP.speed_is_constant g C hC I γ hγ hs hI]
  have htransfer (r : ℝ) (hr : ∀ᶠ s in 𝓝 t, HEq (r • V (φ s)) (U s)) :
      HasCovariantDerivativeAt C (surfaceArc c A j) U t 0 := by
    obtain ⟨D, hzero, hder⟩ := P202.GlobalGaussBonnet.hasCovariantDerivativeAt_congr_curve
      C (hD r) hcurve hr
    have he := tangentZero_heq (S := S) hcurve.eq_of_nhds
    have hz := eq_of_heq (he.symm.trans hzero)
    simpa only [← hz] using hder
  have hparallel : HasCovariantDerivativeAt C (surfaceArc c A j) U t 0 := by
    rcases lt_or_gt_of_ne hreg with hneg | hpos
    · apply htransfer (-b)
      filter_upwards [hdφ.eventually (isOpen_Iio.mem_nhds hneg), hnorm, hconst] with s hs hn hb
      rw [P202.GlobalGaussBonnet.unitTangent_reparam_neg_at g d V φ (deriv φ) s hs,
        hb] at hn
      have he : (-b) • V (φ s) = -(b • V (φ s)) := neg_smul b (V (φ s))
      exact (heq_of_eq he).trans hn
    · apply htransfer b
      filter_upwards [hdφ.eventually (isOpen_Ioi.mem_nhds hpos), hnorm, hconst] with s hs hn hb
      rwa [P202.GlobalGaussBonnet.unitTangent_reparam_pos_at g d V φ (deriv φ) s hs, hb] at hn
  have hz : covariantDerivative C (surfaceArc c A j) U t = 0 :=
    P202.Geometry.CurveCovariantDerivative.covariantDerivativeWithin_eq C
      (mem_univ t) uniqueDiffWithinAt_univ hparallel
  rw [geodesicIntegrand_eq_pairing g C o c hc hq A j ht]
  change pairing g (surfaceArc c A j t) (covariantDerivative C (surfaceArc c A j) U t)
    (rotation g o _ (U t)) = 0
  rw [hz]
  simp [pairing]

end JointGeometry.Triangle

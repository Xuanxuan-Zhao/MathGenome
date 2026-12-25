import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C05_03
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_SphereChart
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_TriangleGB
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
noncomputable section

namespace JointGeometry.SphericalExcess

open Set Filter MeasureTheory
open scoped BigOperators CompactlySupported RealInnerProductSpace Topology
open SpaceFormSpecs SphericalTriangleSpecs SphereChartSpecs
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.SpaceFormData (E)
open P202.Geometry.EuclideanSphericalModels
open P202.GeodesicData P202.MetricData
open P202Specs.LocalGaussBonnet (chartPoint)

private abbrev MetricPlane := P202Specs.PlanarRegionTopology.Plane
private abbrev coordEquiv := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)
private abbrev liftChart (c : Chart) (x : Plane) : Sphere 2 := c.symm (point x)
open P202Specs.ChartRegionStokes (chartTarget modelPoint)

private abbrev B := sphericalModel 2 1 zero_lt_one
private abbrev S := B.manifold

open private height vertexLift planeCoordinates coordinates_vertexLift centralChart centralChart_mem
  centralChart_spec smooth_normalizedLift chart_region chart_interior chart_side chart_edges_regular whole_target_positive
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_SphereChart

private theorem rotate_eq_add (i : Fin 3) : finRotate 3 i = i + 1 := by
  fin_cases i <;> rfl

private theorem chart_det_pos (T : SphericalTriangleSpecs.Triangle) (w : E 3) (hw : ‖w‖ = 1)
    (h : ∀ i, 0 < height w (T.vertex i).val) :
    let v := fun i => coordEquiv.symm (centralChart T w hw h (T.vertex i)).val
    0 < JointGeometry.Triangle.det (v 1 - v 0) (v 2 - v 0) := by
  intro v
  have hv (i : Fin 3) : coordEquiv (v i - v 0) =
      planeCoordinates T w (vertexLift T w i) - planeCoordinates T w (vertexLift T w 0) := by
    change planeCoordinates T w (vertexLift T w i - w) -
      planeCoordinates T w (vertexLift T w 0 - w) = _
    simp only [map_sub]
    abel
  change 0 < coordEquiv (v 1 - v 0) 0 * coordEquiv (v 2 - v 0) 1 -
    coordEquiv (v 1 - v 0) 1 * coordEquiv (v 2 - v 0) 0
  rw [hv, hv]
  norm_num [coordinates_vertexLift T w h]

private theorem inverse_image_eq {c : Chart} {U : Set (Sphere 2)} (hU : U ⊆ c.source) :
    liftChart c '' ((fun p => (c p).val) '' U) = U := by
  rw [image_image]
  exact Set.image_congr (fun p hp => c.left_inv (hU hp)) |>.trans (Set.image_id U)

private theorem geodesic_edge (T : SphericalTriangleSpecs.Triangle) (c : Chart)
    (htarget : c.target = univ) (hv : ∀ i, T.vertex i ∈ c.source) (he : EdgeRegular T c)
    (hs : ∀ i, (fun p => (c p).val) '' side T i =
      segment ℝ (c (T.vertex (i + 1))).val (c (T.vertex (i + 2))).val)
    (hsub : ∀ i, side T i ⊆ c.source)
    (hF : ContDiff ℝ (⊤ : ℕ∞) (fun x => (liftChart c x).val))
    (i : Fin 3) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ (I : D13Unified.OpenTimeInterval) (γ : ℝ → Phase S) (φ : ℝ → ℝ),
      IsGeodesicOn S B.connection I.carrier γ ∧ ContDiffAt ℝ 1 φ t ∧
      deriv φ t ≠ 0 ∧ φ t ∈ I.carrier ∧
      (fun s => (γ (φ s)).1) =ᶠ[𝓝 t]
        (fun s => chartPoint c (JointGeometry.Triangle.side (fun j => coordEquiv.symm (c (T.vertex j)).val) i s)) := by
  let k : Fin 3 := i + 2
  let p := T.vertex i
  let v := fun j => (c (T.vertex j)).val
  let edge := fun s : ℝ => liftChart c (AffineMap.lineMap (v i) (v (i + 1)) s)
  let len := sideLength T k
  have ha : k + 1 = i := by dsimp [k]; omega
  have hb : k + 2 = i + 1 := by dsimp [k]; omega
  have hij : i ≠ i + 1 := by omega
  have hRound := SphereChart.standard_unit_sphere_isRound
  obtain ⟨γ, hγ, hmin, _, htrace⟩ := SphericalSides.side_is_minor_arc hRound T k
  have hstart : (γ 0).1 = p := by simpa only [ha] using hmin.2.1
  obtain ⟨horth, _, hform⟩ := hRound.geodesic_formula γ hγ
  let e := B.ambientVector (γ 0).1 (γ 0).2
  have horth' : ⟪p.val, e⟫ = 0 := by
    change ⟪(γ 0).1.val, e⟫ = 0 at horth
    rw [← hstart]
    exact horth
  have hf (s : ℝ) : (γ s).1.val = Real.cos s • p.val + Real.sin s • e := by
    simpa only [hstart] using hform s
  obtain ⟨_, hπ⟩ := SphericalSides.sideLength_bounds T k
  let f := fun s : ℝ => ⟪p.val, (edge s).val⟫
  let φ := fun s : ℝ => Real.arccos (f s)
  have hparam (s : ℝ) (hs' : s ∈ Ioo (0 : ℝ) 1) :
      ∃ r ∈ Ioc 0 len, (γ r).1 = edge s ∧ f s = Real.cos r := by
    have hseg : AffineMap.lineMap (v i) (v (i + 1)) s ∈ segment ℝ (v i) (v (i + 1)) :=
      lineMap_mem_segment ℝ (v i) (v (i + 1)) ⟨hs'.1.le, hs'.2.le⟩
    have hh := hs k
    rw [ha, hb] at hh
    have hm : edge s ∈ side T k := by
      have heq := inverse_image_eq (hsub k)
      rw [hh] at heq
      rw [← heq]
      exact mem_image_of_mem _ hseg
    change side T k = _ at htrace
    rw [htrace] at hm
    obtain ⟨r, hr, hre⟩ := hm
    change (γ r).1 = edge s at hre
    have hr0 : 0 < r := by
      by_contra! hle
      have hz : r = 0 := le_antisymm hle hr.1
      have heq : AffineMap.lineMap (v i) (v (i + 1)) s = v i := by
        have hval := c.right_inv (show point (AffineMap.lineMap (v i) (v (i + 1)) s) ∈
          c.target from htarget ▸ mem_univ _)
        change c (edge s) = _ at hval
        rw [← hre, hz, hstart] at hval
        exact (congrArg Subtype.val hval).symm
      have hdiff : v (i + 1) - v i ≠ 0 := by
        intro hz'
        exact hij ((T.independent.injective) (congrArg Subtype.val
          (c.injOn (hv i) (hv (i + 1)) (Subtype.ext (sub_eq_zero.mp hz').symm))))
      rw [AffineMap.lineMap_apply_module', add_eq_right] at heq
      exact hdiff ((smul_eq_zero.mp heq).resolve_left hs'.1.ne')
    refine ⟨r, ⟨hr0, hr.2⟩, hre, ?_⟩
    have hp : ⟪p.val, p.val⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, (mem_sphere_zero_iff_norm.mp p.property), one_pow]
    change ⟪p.val, (edge s).val⟫ = _
    rw [← hre, hf, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      hp, horth', mul_one, mul_zero, add_zero]
  obtain ⟨r, hr, _, hfr⟩ := hparam t ht
  have hlo : -1 < f t := by
    rw [hfr, ← Real.cos_pi]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi hr.1.le le_rfl (hr.2.trans_lt hπ)
  have hhi : f t < 1 := by
    rw [hfr, ← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (hr.2.trans hπ.le) hr.1
  obtain ⟨d, hd, hdedge⟩ := (he i (i + 1) hij).1 t ⟨ht.1.le, ht.2.le⟩
  change HasDerivAt (fun s => (edge s).val) d t at hdedge
  have hfs : ContDiffAt ℝ 1 f t :=
    (innerSL ℝ p.val).contDiff.contDiffAt.comp t
      (show ContDiffAt ℝ 1 (fun s => (edge s).val) t from by
        have hline : ContDiff ℝ 1 (fun s : ℝ => AffineMap.lineMap (v i) (v (i + 1)) s) := by
          simp only [AffineMap.lineMap_apply_module']
          exact (contDiff_id.smul contDiff_const).add contDiff_const
        exact (hF.of_le (by simp)).contDiffAt.comp t hline.contDiffAt)
  have hφ : ContDiffAt ℝ 1 φ t :=
    (Real.contDiffAt_arccos hlo.ne' hhi.ne).comp t hfs
  have heq : (fun s => (γ (φ s)).1) =ᶠ[𝓝 t] edge := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs'
    obtain ⟨u, hu, hue, hfu⟩ := hparam s hs'
    have hφu : φ s = u := by
      change Real.arccos (f s) = u
      rw [hfu, Real.arccos_cos hu.1.le (hu.2.trans hπ.le)]
    rw [hφu, hue]
  refine ⟨D13Unified.OpenTimeInterval.whole, γ, φ, hγ.2.1, hφ, ?_, mem_univ _, ?_⟩
  · intro hzero
    have hcurve : DifferentiableAt ℝ (fun s : ℝ => Real.cos s • p.val + Real.sin s • e) (φ t) :=
      (Real.differentiable_cos.differentiableAt.smul_const _).add
        (Real.differentiable_sin.differentiableAt.smul_const _)
    have hcomp := hcurve.hasDerivAt.scomp t (hφ.differentiableAt (by simp)).hasDerivAt
    rw [hzero, zero_smul] at hcomp
    apply hd
    apply hdedge.unique
    apply hcomp.congr_of_eventuallyEq
    filter_upwards [heq] with s hs'
    exact (congrArg Subtype.val hs').symm.trans (hf (φ s))
  · refine heq.mono fun s hs' => hs'.trans ?_
    change c.symm (point (AffineMap.lineMap (v i) (v (i + 1)) s)) =
      c.symm (modelPoint (JointGeometry.Triangle.side _ i s))
    apply congrArg c.symm
    apply Subtype.ext
    change AffineMap.lineMap (v i) (v (i + 1)) s =
      coordEquiv (JointGeometry.Triangle.side (fun j => coordEquiv.symm (v j)) i s)
    simp [JointGeometry.Triangle.side, AffineMap.lineMap_apply_module', add_comm]
    rfl


private theorem ambient_chartVector (c : Chart) (hc : c ∈ S.smoothStructure.val)
    (ht : c.target = univ) (hF : ContDiff ℝ (⊤ : ℕ∞) (fun x => (liftChart c x).val))
    (x u : MetricPlane) :
    B.ambientVector (chartPoint c x) (P202Specs.MetricBoundaryTurning.chartVector c hc x u) =
      fderiv ℝ (fun y => (liftChart c y).val) (coordEquiv x) (coordEquiv u) := by
  classical
  let p := chartPoint c x
  let d := euclideanChart 3
  let hs : p ∈ c.source := c.map_target (ht ▸ mem_univ _)
  let hd : p.val ∈ d.source := by simp [d]
  let K := (tangentStructure S).fiberCoordinates
  let F := (tangentStructure (euclideanManifold 3)).fiberCoordinates
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  let H := fun y : Plane => L (liftChart c y).val
  have hx : (c p).val = coordEquiv x :=
    congrArg Subtype.val (c.right_inv (ht ▸ mem_univ (modelPoint x)))
  have hH : ContDiff ℝ (⊤ : ℕ∞) H := L.contDiff.comp hF
  have hrep : (fun q => H (c q).val) =ᶠ[𝓝 p] (fun q => (d q.val).val) := by
    filter_upwards [c.open_source.mem_nhds hs] with q hq
    change L (c.symm (c q)).val = _
    rw [c.left_inv hq]
    rfl
  let v := P202Specs.MetricBoundaryTurning.chartVector c hc x u
  have hv : K.equiv c hc p hs v = coordEquiv u := by
    change K.equiv c hc p hs
      (if h : modelPoint x ∈ c.target then
        (K.equiv c hc p (c.map_target h)).symm (coordEquiv u) else 0) = coordEquiv u
    rw [dite_eq_left (ht ▸ mem_univ (modelPoint x))]
    exact LinearEquiv.apply_symm_apply _ _
  have hJ := SmoothManifolds.differential_jacobian
    S (euclideanManifold 3) Subtype.val B.inclusion.smooth p
    (B.inclusion.differential p) (B.inclusion.isDifferential p)
    c d hc (euclideanChart_mem 3) hs hd (K.equiv c hc p hs)
    (F.equiv d (euclideanChart_mem 3) p.val hd)
    (K.isCoordinates c hc p hs) (F.isCoordinates d (euclideanChart_mem 3) p.val hd)
    univ H isOpen_univ (mem_univ _) hH.contDiffOn hrep v
  rw [hx, hv] at hJ
  have hD : fderiv ℝ H (coordEquiv x) =
      L.toContinuousLinearMap.comp (fderiv ℝ (fun y => (liftChart c y).val) (coordEquiv x)) :=
    (L.hasFDerivAt.comp (coordEquiv x) ((hF.differentiable (by simp)) (coordEquiv x)).hasFDerivAt).fderiv
  rw [hD] at hJ
  exact L.injective hJ

private theorem angle_chartVector (c : Chart) (hc : c ∈ S.smoothStructure.val)
    (x u v : MetricPlane) :
    JointGeometry.Triangle.tangentRayAngle (sphereMetric B) c hc x u v =
      InnerProductGeometry.angle
        (B.ambientVector (chartPoint c x) (P202Specs.MetricBoundaryTurning.chartVector c hc x u))
        (B.ambientVector (chartPoint c x) (P202Specs.MetricBoundaryTurning.chartVector c hc x v)) := by
  simp only [JointGeometry.Triangle.tangentRayAngle, InnerProductGeometry.angle]
  change Real.arccos (pairing B.metric _ _ _ /
      (tangentNorm B.metric _ _ * tangentNorm B.metric _ _)) = _
  rw [spherical_model_pairing, spherical_model_norm, spherical_model_norm]
  rfl

private theorem corner_angle (T : SphericalTriangleSpecs.Triangle) (c : Chart)
    (hc : c ∈ S.smoothStructure.val) (ht : c.target = univ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) (fun x => (liftChart c x).val))
    (he : EdgeRegular T c) (i : Fin 3) :
    let v := fun j => coordEquiv.symm (c (T.vertex j)).val
    JointGeometry.Triangle.tangentRayAngle (sphereMetric B) c hc (v i)
      (v (i + 2) - v i) (v (i + 1) - v i) = angle T i := by
  intro v
  let a := fun j => (c (T.vertex j)).val
  have hderiv (j : Fin 3) :
      deriv (fun t : ℝ => (liftChart c (AffineMap.lineMap (a i) (a j) t)).val) 0 =
        fderiv ℝ (fun x => (liftChart c x).val) (a i) (a j - a i) := by
    have hd : HasDerivAt (fun t : ℝ => AffineMap.lineMap (a i) (a j) t) (a j - a i) 0 := by
      simpa only [AffineMap.lineMap_apply_module', id_eq, one_smul] using
        (((hasDerivAt_id (0 : ℝ)).smul_const (a j - a i)).add_const (a i))
    have hcomp :=
      (((hF.differentiable (by simp)) (AffineMap.lineMap (a i) (a j) 0)).hasFDerivAt).comp_hasDerivAt 0 hd
    simpa only [AffineMap.lineMap_apply_zero, Function.comp_def] using hcomp.deriv
  rw [angle_chartVector, InnerProductGeometry.angle, ambient_chartVector c hc ht hF,
    ambient_chartVector c hc ht hF]
  change Real.arccos (⟪fderiv ℝ _ (a i) (a (i + 2) - a i),
    fderiv ℝ _ (a i) (a (i + 1) - a i)⟫ /
      (‖fderiv ℝ _ (a i) (a (i + 2) - a i)‖ * ‖fderiv ℝ _ (a i) (a (i + 1) - a i)‖)) = _
  rw [← hderiv, ← hderiv, real_inner_comm, mul_comm]
  exact SphereChart.edge_corner_angle T c he i

/-- Girard's area formula for the convex spherical triangle. -/
theorem sphericalAngularExcess : SphericalExcessSpecs.sphericalAngularExcessType := by
  let : MeasurableSpace (Sphere 2) := borel (Sphere 2)
  obtain ⟨μ, hμ, hunique⟩ :=
    P202.Geometry.RiemannianVolume.measure_representation_exists (sphereMetric B)
  refine ⟨μ, hμ.1, hμ.2.1, hμ.2.2, ?_⟩
  intro T
  obtain ⟨w, hw, h, hT⟩ := SphericalSides.open_hemisphere T
  let c := centralChart T w hw h
  have hc : c ∈ S.smoothStructure.val := centralChart_mem T hw h
  have hg := centralChart_spec T w hw h hT
  have ht : c.target = univ := hg.target
  obtain ⟨_, o, _, _, ho⟩ := whole_target_positive c hc ht
  let v := fun i => coordEquiv.symm (c (T.vertex i)).val
  have hdet : 0 < JointGeometry.Triangle.det (v 1 - v 0) (v 2 - v 0) :=
    chart_det_pos T w hw h
  have hF : ContDiff ℝ (⊤ : ℕ∞) (fun x => (liftChart c x).val) := by
    have heq := funext hg.inverse
    change ContDiff ℝ (⊤ : ℕ∞) (fun x => (c.symm (point x)).val)
    rw [heq]
    exact smooth_normalizedLift hw hg.tangent
  have hsubset : convexHull ℝ (range v) ⊆ chartTarget c := by
    intro x _
    change modelPoint x ∈ c.target
    exact ht ▸ mem_univ (modelPoint x)
  have hsubside (i : Fin 3) : side T i ⊆ c.source := by
    rintro p ⟨a, b, ha, hb, hp⟩
    apply hg.contains
    let hsum : Fin 3 → ℝ := fun (j : Fin 3) => (if j = i + 1 then a else 0) + (if j = i + 2 then b else 0)
    refine ⟨hsum, fun j => add_nonneg (ite_nonneg ha le_rfl) (ite_nonneg hb le_rfl), ?_⟩
    rw [hp]
    simp [hsum, add_smul, Finset.sum_add_distrib]
  obtain ⟨R, hR, hconst⟩ := SphereChart.standard_unit_sphere_isRound.curvature
  have hκ (x : MetricPlane) (_ : x ∈ convexHull ℝ (range v)) :
      P202Specs.LocalGaussBonnet.gaussianCurvature (sphereMetric B) R (chartPoint c x) = 1 := by
    rw [P202.LocalGaussBonnet.gaussianCurvature_eq_referenceSectional]
    apply hconst
  obtain ⟨ν, hreg, hfin, hint, harea, _, hopen, hGB⟩ :=
    JointGeometry.Triangle.triangleGaussBonnet (sphereMetric B) B.connection B.leviCivita
      R hR o c hc ho v hdet hsubset 1 hκ
      (geodesic_edge T c ht hg.vertices (chart_edges_regular T hw h) (chart_side T hw h hT) hsubside hF)
  have hν : ν = μ := hunique ν ⟨hreg, hfin, hint⟩
  subst ν
  have hull : coordEquiv.symm '' convexHull ℝ (range (fun i => (c (T.vertex i)).val)) =
      convexHull ℝ (range v) := by
    calc
      _ = convexHull ℝ (coordEquiv.symm '' range (fun i => (c (T.vertex i)).val)) :=
        LinearMap.image_convexHull coordEquiv.symm.toLinearMap _
      _ = _ := by rw [← Set.range_comp]; rfl
  have hLift (U : Set Plane) :
      chartPoint c '' (coordEquiv.symm '' U) = liftChart c '' U := by
    rw [image_image]
    rfl
  have hclosed : chartPoint c '' convexHull ℝ (range v) = region T := by
    rw [← hull, hLift, ← chart_region T hw h hT]
    exact inverse_image_eq hg.contains
  have hopen' : chartPoint c '' _root_.interior (convexHull ℝ (range v)) = interior T := by
    rw [← hull]
    change chartPoint c '' _root_.interior (coordEquiv.symm.toHomeomorph '' _) = _
    rw [← coordEquiv.symm.toHomeomorph.image_interior]
    change chartPoint c '' (coordEquiv.symm '' _) = _
    rw [hLift, ← chart_interior T hw h hT]
    apply inverse_image_eq
    rintro p ⟨a, ha, hp⟩
    exact hg.contains ⟨a, fun j => (ha j).le, hp⟩
  rw [hclosed] at harea hGB
  rw [hclosed, hopen'] at hopen
  refine ⟨harea, hopen, ?_⟩
  have hcorner (i : Fin 3) :
      JointGeometry.Triangle.tangentRayAngle (sphereMetric B) c hc (v (finRotate 3 i))
        (v i - v (finRotate 3 i)) (v (finRotate 3 (finRotate 3 i)) - v (finRotate 3 i)) =
          angle T (finRotate 3 i) := by
    have hi : finRotate 3 i + 2 = i := by rw [rotate_eq_add]; omega
    have hj := rotate_eq_add (finRotate 3 i)
    simpa only [hi, ← hj] using corner_angle T c hc ht hF (chart_edges_regular T hw h) (finRotate 3 i)
  simp only [hcorner, one_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hGB
  rw [Equiv.sum_comp (finRotate 3) (angle T)] at hGB
  norm_num at hGB
  linarith only [hGB]

end JointGeometry.SphericalExcess

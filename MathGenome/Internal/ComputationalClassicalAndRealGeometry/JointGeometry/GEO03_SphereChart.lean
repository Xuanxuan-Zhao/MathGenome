import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_SphereChart
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_SphericalSides
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.EuclideanSphericalModels
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Orientations.ProjectivePlane

set_option autoImplicit false
noncomputable section

namespace JointGeometry.SphereChart

open JointGeometry.SpaceFormSpecs JointGeometry.SphericalTriangleSpecs
open JointGeometry.SphereChartSpecs
open SmoothManifolds.ModelData SmoothManifolds.AtlasData
open P202.SpaceFormData (E)
open Set
open scoped RealInnerProductSpace BigOperators

private theorem unit_norm (p : Sphere 2) : ‖p.val‖ = 1 :=
  mem_sphere_zero_iff_norm.mp p.property

private theorem pole_dot {w : E 3} (hw : ‖w‖ = 1) : ⟪w, w⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, hw, one_pow]

private def height (w : E 3) : E 3 →L[ℝ] ℝ := innerSL ℝ w

private def vertexLift (T : Triangle) (w : E 3) (i : Fin 3) : E 3 :=
  (height w (T.vertex i).val)⁻¹ • (T.vertex i).val

private def planeCoordinates (T : Triangle) (w : E 3) : E 3 →L[ℝ] Plane :=
  ContinuousLinearMap.pi fun j : Fin 2 =>
    height w (T.vertex j.succ).val • ((vertexBasis T).coord j.succ).toContinuousLinearMap

private def planeDirections (T : Triangle) (w : E 3) : Plane →L[ℝ] E 3 :=
  ∑ j : Fin 2, (ContinuousLinearMap.proj j).smulRight
    (vertexLift T w j.succ - vertexLift T w 0)

private theorem height_vertexLift (T : Triangle) (w : E 3)
    (h : ∀ i, 0 < height w (T.vertex i).val) (i : Fin 3) :
    height w (vertexLift T w i) = 1 := by
  simp [vertexLift, (h i).ne']

private theorem planeDirections_apply (T : Triangle) (w : E 3) (y : Plane) :
    planeDirections T w y = ∑ j : Fin 2, y j •
      (vertexLift T w j.succ - vertexLift T w 0) := by
  simp [planeDirections]

private theorem directions_tangent (T : Triangle) (w : E 3)
    (h : ∀ i, 0 < height w (T.vertex i).val) (y : Plane) :
    height w (planeDirections T w y) = 0 := by
  rw [planeDirections_apply, map_sum]
  simp [height_vertexLift T w h]

private theorem coordinates_vertexLift (T : Triangle) (w : E 3)
    (h : ∀ i, 0 < height w (T.vertex i).val) (i : Fin 3) (j : Fin 2) :
    planeCoordinates T w (vertexLift T w i) j = if j.succ = i then 1 else 0 := by
  change height w (T.vertex j.succ).val *
    (vertexBasis T).coord j.succ (vertexLift T w i) = _
  rw [vertexLift, map_smul, smul_eq_mul, ← vertexBasis_apply T i]
  simp only [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  by_cases he : j.succ = i
  · subst i
    rw [vertexBasis_apply]
    simp [(h j.succ).ne']
  · simp [he, Ne.symm he]

private theorem coordinates_directions (T : Triangle) (w : E 3)
    (h : ∀ i, 0 < height w (T.vertex i).val) (y : Plane) :
    planeCoordinates T w (planeDirections T w y) = y := by
  ext k
  rw [planeDirections_apply, map_sum, Finset.sum_apply]
  simp [map_smul, map_sub, coordinates_vertexLift T w h, Fin.succ_ne_zero]

private theorem directions_coordinates (T : Triangle) (w : E 3)
    (h : ∀ i, 0 < height w (T.vertex i).val) (x : E 3) :
    planeDirections T w (planeCoordinates T w x) =
      x - height w x • vertexLift T w 0 := by
  let d := fun i => (vertexBasis T).coord i x * height w (T.vertex i).val
  have he (i : Fin 3) :
      d i • vertexLift T w i = (vertexBasis T).coord i x • (T.vertex i).val := by
    simp [d, vertexLift, smul_smul, (h i).ne']
  have hx : ∑ i, d i • vertexLift T w i = x := by
    simp_rw [he, ← vertexBasis_apply T]
    exact (vertexBasis T).sum_repr x
  have hh : ∑ i, d i = height w x := by
    rw [← hx, map_sum]
    simp [height_vertexLift T w h]
  have hd (j : Fin 2) : planeCoordinates T w x j = d j.succ := mul_comm _ _
  calc
    _ = (∑ i, d i • vertexLift T w i) - (∑ i, d i) • vertexLift T w 0 := by
      rw [planeDirections_apply]
      simp_rw [hd, smul_sub]
      rw [Fin.sum_univ_succ (fun i => d i • vertexLift T w i), Fin.sum_univ_succ d,
        Finset.sum_sub_distrib, add_smul, Finset.sum_smul]
      abel
    _ = _ := by rw [hx, hh]

private theorem lift_height {w : E 3} (hw : ‖w‖ = 1) {J : Plane →L[ℝ] E 3}
    (hJ : ∀ y, height w (J y) = 0) (y : Plane) :
    height w (planeLift w J y) = 1 := by
  have hh : height w w = 1 := pole_dot hw
  simp [planeLift, hh, hJ]

private theorem lift_ne_zero {w : E 3} (hw : ‖w‖ = 1) {J : Plane →L[ℝ] E 3}
    (hJ : ∀ y, height w (J y) = 0) (y : Plane) : planeLift w J y ≠ 0 := by
  intro hz
  simpa [hz] using lift_height hw hJ y

private def liftSphere {w : E 3} (hw : ‖w‖ = 1) {J : Plane →L[ℝ] E 3}
    (hJ : ∀ y, height w (J y) = 0) (y : Plane) : Sphere 2 :=
  ⟨normalize (planeLift w J y), mem_sphere_zero_iff_norm.mpr (by
    rw [SphereChartSpecs.normalize, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (lift_ne_zero hw hJ y))])⟩

private theorem liftSphere_height {w : E 3} (hw : ‖w‖ = 1) {J : Plane →L[ℝ] E 3}
    (hJ : ∀ y, height w (J y) = 0) (y : Plane) :
    height w (liftSphere hw hJ y).val = ‖planeLift w J y‖⁻¹ := by
  change height w (‖planeLift w J y‖⁻¹ • planeLift w J y) = _
  simp [lift_height hw hJ]

private theorem liftSphere_mem {w : E 3} (hw : ‖w‖ = 1) {J : Plane →L[ℝ] E 3}
    (hJ : ∀ y, height w (J y) = 0) (y : Plane) : liftSphere hw hJ y ∈ hemisphere w := by
  change 0 < height w (liftSphere hw hJ y).val
  rw [liftSphere_height hw hJ]
  exact inv_pos.mpr (norm_pos_iff.mpr (lift_ne_zero hw hJ y))

private theorem proj_lift {w : E 3} (hw : ‖w‖ = 1)
    {L : E 3 →L[ℝ] Plane} {J : Plane →L[ℝ] E 3}
    (hJ : ∀ y, height w (J y) = 0) (hL : ∀ y, L (J y) = y) (y : Plane) :
    project w L (liftSphere hw hJ y).val = y := by
  change L ((height w (liftSphere hw hJ y).val)⁻¹ •
    (‖planeLift w J y‖⁻¹ • planeLift w J y) - w) = y
  rw [liftSphere_height hw hJ, inv_inv, smul_smul,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr (lift_ne_zero hw hJ y)), one_smul]
  simpa [planeLift] using hL y

private theorem lift_proj (T : Triangle) {w : E 3} (hw : ‖w‖ = 1)
    (h : ∀ i, 0 < height w (T.vertex i).val) (p : Sphere 2) (hp : p ∈ hemisphere w) :
    liftSphere hw (directions_tangent T w h) (project w (planeCoordinates T w) p.val) = p := by
  change 0 < height w p.val at hp
  have hh : height w w = 1 := pole_dot hw
  have hzero : height w ((height w p.val)⁻¹ • p.val - w) = 0 := by
    simp [hh, hp.ne']
  have he : planeLift w (planeDirections T w) (project w (planeCoordinates T w) p.val) =
      (height w p.val)⁻¹ • p.val := by
    change w + planeDirections T w
      (planeCoordinates T w ((height w p.val)⁻¹ • p.val - w)) = _
    rw [directions_coordinates T w h, hzero, zero_smul, sub_zero]
    abel
  apply Subtype.ext
  change normalize (planeLift w (planeDirections T w) (project w (planeCoordinates T w) p.val)) = _
  rw [he, SphereChartSpecs.normalize, norm_smul, unit_norm, mul_one, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hp), inv_inv, smul_smul, mul_inv_cancel₀ hp.ne', one_smul]

private def centralChart (T : Triangle) (w : E 3) (hw : ‖w‖ = 1)
    (h : ∀ i, 0 < height w (T.vertex i).val) : Chart where
  toFun p := point (project w (planeCoordinates T w) p.val)
  invFun y := liftSphere hw (directions_tangent T w h) y.val
  source := hemisphere w
  target := univ
  map_source' := fun _ _ => mem_univ _
  map_target' := fun y _ => liftSphere_mem hw (directions_tangent T w h) y.val
  left_inv' p hp := lift_proj T hw h p hp
  right_inv' y _ := Subtype.ext
    (proj_lift hw (directions_tangent T w h) (coordinates_directions T w h) y.val)
  open_source := isOpen_lt continuous_const ((height w).continuous.comp continuous_subtype_val)
  open_target := isOpen_univ
  continuousOn_toFun := by
    apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    apply (planeCoordinates T w).continuous.comp_continuousOn
    apply ContinuousOn.sub
    · exact (((height w).continuous.comp continuous_subtype_val).continuousOn.inv₀
        (fun p hp => (show 0 < height w p.val from hp).ne')).smul
        continuous_subtype_val.continuousOn
    · exact continuousOn_const
  continuousOn_invFun := by
    apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    have hc : Continuous (fun y : ModelSpace 2 .euclidean =>
        planeLift w (planeDirections T w) y.val) :=
      continuous_const.add ((planeDirections T w).continuous.comp continuous_subtype_val)
    exact (hc.norm.continuousOn.inv₀ (fun y _ =>
      norm_ne_zero_iff.mpr (lift_ne_zero hw (directions_tangent T w h) y.val))).smul hc.continuousOn

private theorem centralChart_spec (T : Triangle) (w : E 3) (hw : ‖w‖ = 1)
    (h : ∀ i, 0 < height w (T.vertex i).val)
    (hT : ∀ p ∈ region T, 0 < height w p.val) :
    Gnomonic T w (planeCoordinates T w) (planeDirections T w) (centralChart T w hw h) :=
  ⟨hw, directions_tangent T w h, coordinates_directions T w h, rfl, rfl, hT, h,
    fun _ _ => rfl, fun _ => rfl⟩

theorem exists_gnomonic (T : Triangle) :
    ∃ (w : E 3) (L : E 3 →L[ℝ] Plane) (J : Plane →L[ℝ] E 3)
      (c : Chart), Gnomonic T w L J c := by
  obtain ⟨w, hw, h, hT⟩ := SphericalSides.open_hemisphere T
  exact ⟨w, _, _, _, centralChart_spec T w hw h hT⟩


open P202.Geometry.EuclideanSphericalModels
open SmoothManifolds.SphereTorusData (IsHemisphereChart unitBall omitCoordinate squareSum)

private theorem smooth_planeLift (w : E 3) (J : Plane →L[ℝ] E 3) :
    ContDiff ℝ (⊤ : ℕ∞) (planeLift w J) :=
  contDiff_const.add J.contDiff

private theorem smooth_normalizedLift {w : E 3} {J : Plane →L[ℝ] E 3}
    (hw : ‖w‖ = 1) (hJ : ∀ y, height w (J y) = 0) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y => SphereChartSpecs.normalize (planeLift w J y)) := by
  have h := smooth_planeLift w J
  exact ((h.norm ℝ (lift_ne_zero hw hJ)).inv (fun y => norm_ne_zero_iff.mpr
    (lift_ne_zero hw hJ y))).smul h

private theorem smooth_projectOn {w : E 3} (L : E 3 →L[ℝ] Plane)
    {f : Plane → E 3} {U : Set Plane}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (hh : ∀ y ∈ U, height w (f y) ≠ 0) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun y => project w L (f y)) U :=
  L.contDiff.comp_contDiffOn
    ((((height w).contDiff.comp_contDiffOn hf).inv hh).smul hf |>.sub contDiffOn_const)

private theorem contDiffOnModel_of_extension {e : ModelChart 2 .euclidean (ModelSpace 2 .euclidean)}
    {f : Plane → Plane}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (point ⁻¹' e.source))
    (he : ∀ y ∈ e.source, f y.val = (e y).val) :
    ContDiffOnModel (⊤ : ℕ∞) e e.source := by
  have hp : Continuous point := continuous_id.subtype_mk _
  intro y hy
  exact ⟨_, e.open_source.preimage hp, (show point y.val = y from Subtype.ext rfl) ▸ hy,
    f, hf, fun z hz _ => he z hz⟩

private theorem standard_compatible (T : Triangle) {w : E 3} (hw : ‖w‖ = 1)
    (h : ∀ i, 0 < height w (T.vertex i).val) {d₀ : ModelChart 2 .euclidean
      (SmoothManifolds.SphereTorusData.Sphere 2)}
    {i : Fin 3} {s : Bool} (hd : IsHemisphereChart i s d₀) :
    ContDiffCompatible (⊤ : ℕ∞) (centralChart T w hw h)
      ((sphereSquareHomeomorph 2 1 zero_lt_one).toOpenPartialHomeomorph.trans d₀) := by
  let c := centralChart T w hw h
  let d := (sphereSquareHomeomorph 2 1 zero_lt_one).toOpenPartialHomeomorph.trans d₀
  let e := c.symm.trans d
  let drop := (omitCLM i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).toContinuousLinearMap
  have hforward (p : Sphere 2) (hp : p ∈ d.source) : (d p).val = drop p.val := by
    rw [OpenPartialHomeomorph.trans_source] at hp
    have h := hd.2.2.1 _ hp.2
    change (d₀ (sphereSquareHomeomorph 2 1 zero_lt_one p)).val = _
    change (d₀ (sphereSquareHomeomorph 2 1 zero_lt_one p)).val = _ at h
    rw [h]
    change omitCoordinate i (WithLp.ofLp ((1 : ℝ)⁻¹ • p.val)) = _
    rw [inv_one, one_smul]
    rfl
  have hback (y : ModelSpace 2 .euclidean) (hy : y ∈ d.target) :
      squareSum y.val < 1 ∧ (d.symm y).val = hemisphereParam i s y.val := by
    have hy' : y ∈ d₀.target := by
      change y ∈ d.symm.source at hy
      change y ∈ (d₀.symm.trans
        (sphereSquareHomeomorph 2 1 zero_lt_one).toOpenPartialHomeomorph.symm).source at hy
      rw [OpenPartialHomeomorph.trans_source] at hy
      exact hy.1
    refine ⟨?_, ?_⟩
    · change y ∈ unitBall 2
      rwa [← hd.2.1]
    ·
      have eq := hd.2.2.2 y hy'
      change (1 : ℝ) • (WithLp.toLp 2 (d₀.symm y).val) = _
      rw [one_smul, eq]
      rfl
  change ContDiffOnModel (⊤ : ℕ∞) e e.source ∧
    ContDiffOnModel (⊤ : ℕ∞) e.symm e.symm.source
  constructor
  · apply contDiffOnModel_of_extension (f := fun y =>
        drop (SphereChartSpecs.normalize (planeLift w (planeDirections T w) y)))
    · exact (drop.contDiff.comp (smooth_normalizedLift hw (directions_tangent T w h))).contDiffOn
    · intro y hy
      have hy' : c.symm y ∈ d.source := by
        change y ∈ (c.symm.trans d).source at hy
        rw [OpenPartialHomeomorph.trans_source] at hy
        exact hy.2
      exact (hforward _ hy').symm
  · apply contDiffOnModel_of_extension (f := fun y =>
        project w (planeCoordinates T w) (hemisphereParam i s y))
    · apply smooth_projectOn
      · apply (hemisphereParam_smooth i s).mono
        intro y hy
        change point y ∈ (d.symm.trans c).source at hy
        rw [OpenPartialHomeomorph.trans_source] at hy
        have hy' : point y ∈ d.target := hy.1
        exact (hback _ hy').1
      · intro y hy
        change point y ∈ (d.symm.trans c).source at hy
        rw [OpenPartialHomeomorph.trans_source] at hy
        have hy' : point y ∈ d.target := hy.1
        change height w (hemisphereParam i s (point y).val) ≠ 0
        rw [← (hback _ hy').2]
        exact (show 0 < height w (d.symm (point y)).val from hy.2).ne'
    · intro y hy
      change y ∈ (d.symm.trans c).source at hy
      rw [OpenPartialHomeomorph.trans_source] at hy
      have hy' : y ∈ d.target := hy.1
      rw [← (hback _ hy').2]
      rfl

private theorem centralChart_mem (T : Triangle) {w : E 3} (hw : ‖w‖ = 1)
    (h : ∀ i, 0 < height w (T.vertex i).val) :
    centralChart T w hw h ∈ (sphereManifold 2 1 zero_lt_one).smoothStructure.val := by
  intro d hd
  obtain ⟨d₀, ⟨i, s, hd₀⟩, rfl⟩ := hd
  exact standard_compatible T hw h hd₀

theorem exists_gnomonic_in_atlas (T : Triangle) :
    ∃ (w : E 3) (L : E 3 →L[ℝ] Plane) (J : Plane →L[ℝ] E 3)
      (c : Chart), c ∈ (sphereManifold 2 1 zero_lt_one).smoothStructure.val ∧
        Gnomonic T w L J c := by
  obtain ⟨w, hw, h, hT⟩ := SphericalSides.open_hemisphere T
  exact ⟨w, _, _, _, centralChart_mem T hw h, centralChart_spec T w hw h hT⟩


/-- Affine barycentric coordinates after intersecting the vertex rays with the plane. -/
private def weight (T : Triangle) (w : E 3) (i : Fin 3) : E 3 →L[ℝ] ℝ :=
  height w (T.vertex i).val • ((vertexBasis T).coord i).toContinuousLinearMap

private theorem sum_weights (T : Triangle) (w : E 3) (x : E 3) :
    ∑ i, weight T w i x = height w x := by
  conv_rhs => rw [← (vertexBasis T).sum_repr x]
  rw [map_sum]
  simp [weight, vertexBasis_apply, mul_comm]

private theorem reconstruct (T : Triangle) (w : E 3)
    (h : ∀ i, 0 < height w (T.vertex i).val) (x : E 3) :
    ∑ i, weight T w i x • vertexLift T w i = x := by
  calc
    _ = ∑ i, (vertexBasis T).coord i x • (vertexBasis T) i := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [weight, vertexLift, smul_apply,
        LinearMap.coe_toContinuousLinearMap', smul_eq_mul, smul_smul, vertexBasis_apply]
      congr 1
      rw [mul_comm (height w (T.vertex i).val), mul_assoc, mul_inv_cancel₀ (h i).ne', mul_one]
    _ = x := (vertexBasis T).sum_repr x

private theorem weight_vertexLift (T : Triangle) (w : E 3)
    (h : ∀ i, 0 < height w (T.vertex i).val) (i j : Fin 3) :
    weight T w i (vertexLift T w j) = if i = j then 1 else 0 := by
  rw [vertexLift, map_smul, smul_eq_mul]
  by_cases eq : i = j
  · subst j
    have hn : height w (vertexBasis T i) ≠ 0 := by rw [vertexBasis_apply]; exact (h i).ne'
    simp [weight, ← vertexBasis_apply, hn]
  · simp [weight, ← vertexBasis_apply, Module.Basis.coord_apply, eq]

private theorem new_planar_vertex (T : Triangle) {w : E 3} (hw : ‖w‖ = 1)
    (h : ∀ i, 0 < height w (T.vertex i).val) (i : Fin 3) :
    planeLift w (planeDirections T w) ((centralChart T w hw h (T.vertex i)).val) =
      vertexLift T w i := by
  change w + planeDirections T w (planeCoordinates T w (vertexLift T w i - w)) = _
  have hh : height w w = 1 := pole_dot hw
  rw [directions_coordinates T w h, map_sub, height_vertexLift T w h, hh, sub_self,
    zero_smul, sub_zero]
  abel

private def barycentric (T : Triangle) (w : E 3) (i : Fin 3) : Plane →ᵃ[ℝ] ℝ where
  toFun y := weight T w i (planeLift w (planeDirections T w) y)
  linear := ((weight T w i).comp (planeDirections T w)).toLinearMap
  map_vadd' p v := by simp [planeLift, add_left_comm]

private theorem barycentric_apply (T : Triangle) (w : E 3) (i : Fin 3) (y : Plane) :
    barycentric T w i y = weight T w i (planeLift w (planeDirections T w) y) := rfl

private theorem barycentric_vertex (T : Triangle) {w : E 3} (hw : ‖w‖ = 1)
    (h : ∀ i, 0 < height w (T.vertex i).val) (i j : Fin 3) :
    barycentric T w i ((centralChart T w hw h (T.vertex j)).val) =
      if i = j then 1 else 0 := by
  rw [barycentric_apply, new_planar_vertex T hw h, weight_vertexLift T w h]

private theorem chart_vertices_independent (T : Triangle) {w : E 3} (hw : ‖w‖ = 1)
    (h : ∀ i, 0 < height w (T.vertex i).val) :
    AffineIndependent ℝ (fun i => (centralChart T w hw h (T.vertex i)).val) := by
  rw [affineIndependent_iff_of_fintype]
  intro a ha hz i
  let f := barycentric T w i
  rw [Finset.weightedVSub_eq_linear_combination _ ha] at hz
  have he := congrArg f.linear hz
  rw [map_zero, map_sum] at he
  have hlin (y : Plane) : f.linear y = f y - f 0 := by
    change weight T w i (planeDirections T w y) =
      weight T w i (w + planeDirections T w y) - weight T w i (w + planeDirections T w 0)
    simp
  simp_rw [map_smul, hlin, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
    ha, zero_smul, sub_zero] at he
  change (∑ j, a j • barycentric T w i (centralChart T w hw h (T.vertex j)).val) = 0 at he
  simpa [barycentric_vertex T hw h, eq_comm] using he

private theorem chart_hull (T : Triangle) {w : E 3} (hw : ‖w‖ = 1)
    (h : ∀ i, 0 < height w (T.vertex i).val) :
    convexHull ℝ (range (fun i => (centralChart T w hw h (T.vertex i)).val)) =
      {y | ∀ i, 0 ≤ barycentric T w i y} := by
  let c := centralChart T w hw h
  let v := fun i => (c (T.vertex i)).val
  apply Subset.antisymm
  · apply convexHull_min
    · rintro _ ⟨j, rfl⟩ i
      rw [barycentric_vertex T hw h]
      split <;> norm_num
    · have he : {y | ∀ i, 0 ≤ barycentric T w i y} =
          ⋂ i, (barycentric T w i) ⁻¹' Ici (0 : ℝ) := by ext; simp
      rw [he]
      apply convex_iInter
      intro i
      exact (convex_Ici (0 : ℝ)).affine_preimage (barycentric T w i)
  · intro y hy
    let b := fun i => barycentric T w i y
    have hb : ∑ i, b i = 1 := by
      change ∑ i, weight T w i (planeLift w (planeDirections T w) y) = 1
      rw [sum_weights, lift_height hw (directions_tangent T w h)]
    apply mem_convexHull_of_exists_fintype b v hy hb (fun i => mem_range_self i)
    have hv (i) : v i = planeCoordinates T w (vertexLift T w i - w) := rfl
    simp_rw [hv, ← map_smul, ← map_sum, smul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_smul, hb, one_smul]
    change planeCoordinates T w
      ((∑ i, weight T w i (planeLift w (planeDirections T w) y) • vertexLift T w i) - w) = _
    rw [reconstruct T w h]
    simpa [planeLift] using coordinates_directions T w h y

private theorem chart_hull_interior (T : Triangle) {w : E 3} (hw : ‖w‖ = 1)
    (h : ∀ i, 0 < height w (T.vertex i).val) :
    _root_.interior (convexHull ℝ (range (fun i => (centralChart T w hw h (T.vertex i)).val))) =
      {y | ∀ i, 0 < barycentric T w i y} := by
  rw [chart_hull T hw h]
  have he : {y | ∀ i, 0 ≤ barycentric T w i y} =
      ⋂ i, (barycentric T w i) ⁻¹' Ici (0 : ℝ) := by ext; simp
  rw [he, interior_iInter_of_finite]
  have hs (i : Fin 3) : Function.Surjective (barycentric T w i) := by
    intro a
    let c := centralChart T w hw h
    let j := i + 1
    have hne : i ≠ j := by dsimp [j]; omega
    refine ⟨AffineMap.lineMap (c (T.vertex j)).val (c (T.vertex i)).val a, ?_⟩
    rw [AffineMap.apply_lineMap, barycentric_vertex T hw h, ite_eq_right hne,
      barycentric_vertex T hw h, ite_eq_left rfl]
    rw [AffineMap.lineMap_apply_module]
    simp
  have hc (i : Fin 3) : Continuous (barycentric T w i) :=
    (weight T w i).continuous.comp (continuous_const.add (planeDirections T w).continuous)
  ext y
  simp only [mem_iInter, mem_ofPred_eq]
  apply forall_congr'
  intro i
  rw [← ((barycentric T w i).isOpenMap (hc i) (hs i)).preimage_interior_eq_interior_preimage
    (hc i), interior_Ici]
  rfl


private theorem vertex_coords (T : Triangle) {x : E 3} {a : Fin 3 → ℝ}
    (hx : x = ∑ i, a i • (T.vertex i).val) (i : Fin 3) :
    (vertexBasis T).coord i x = a i := by
  rw [hx]
  simp [← vertexBasis_apply, Module.Basis.coord_apply, Finsupp.single_apply]

private theorem coords_liftSphere (T : Triangle) {w : E 3} (hw : ‖w‖ = 1)
    (h : ∀ i, 0 < height w (T.vertex i).val) (y : Plane) (i : Fin 3) :
    (vertexBasis T).coord i (liftSphere hw (directions_tangent T w h) y).val =
      (‖planeLift w (planeDirections T w) y‖⁻¹ * (height w (T.vertex i).val)⁻¹) *
        barycentric T w i y := by
  change (vertexBasis T).coord i
      (‖planeLift w (planeDirections T w) y‖⁻¹ • planeLift w (planeDirections T w) y) = _
  rw [map_smul, smul_eq_mul, barycentric_apply]
  have hd := (h i).ne'
  change _ = (_ * (height w (T.vertex i).val)⁻¹) *
    (height w (T.vertex i).val * (vertexBasis T).coord i (planeLift w (planeDirections T w) y))
  rw [mul_assoc, ← mul_assoc ((height w (T.vertex i).val)⁻¹), inv_mul_cancel₀ hd, one_mul]

private theorem coords_factor_pos (T : Triangle) {w : E 3} (hw : ‖w‖ = 1)
    (h : ∀ i, 0 < height w (T.vertex i).val) (y : Plane) (i : Fin 3) :
    0 < ‖planeLift w (planeDirections T w) y‖⁻¹ * (height w (T.vertex i).val)⁻¹ :=
  mul_pos (inv_pos.mpr (norm_pos_iff.mpr (lift_ne_zero hw (directions_tangent T w h) y)))
    (inv_pos.mpr (h i))

private theorem region_iff_coords (T : Triangle) (p : Sphere 2) :
    p ∈ region T ↔ ∀ i, 0 ≤ (vertexBasis T).coord i p.val := by
  constructor
  · rintro ⟨a, ha, hp⟩ i
    rw [vertex_coords T hp]
    exact ha i
  · intro hp
    refine ⟨fun i => (vertexBasis T).coord i p.val, hp, ?_⟩
    simp_rw [← vertexBasis_apply]
    exact ((vertexBasis T).sum_repr p.val).symm

private theorem interior_iff_coords (T : Triangle) (p : Sphere 2) :
    p ∈ SphericalTriangleSpecs.interior T ↔ ∀ i, 0 < (vertexBasis T).coord i p.val := by
  constructor
  · rintro ⟨a, ha, hp⟩ i
    rw [vertex_coords T hp]
    exact ha i
  · intro hp
    refine ⟨fun i => (vertexBasis T).coord i p.val, hp, ?_⟩
    simp_rw [← vertexBasis_apply]
    exact ((vertexBasis T).sum_repr p.val).symm

private theorem image_iff_lift (T : Triangle) {w : E 3} (hw : ‖w‖ = 1)
    (h : ∀ i, 0 < height w (T.vertex i).val) {U : Set (Sphere 2)}
    (hU : U ⊆ hemisphere w) (y : Plane) :
    y ∈ (fun p => (centralChart T w hw h p).val) '' U ↔
      liftSphere hw (directions_tangent T w h) y ∈ U := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    change liftSphere hw (directions_tangent T w h)
      (project w (planeCoordinates T w) x.val) ∈ U
    rwa [lift_proj T hw h x (hU hx)]
  · intro hy
    exact ⟨_, hy, proj_lift hw (directions_tangent T w h) (coordinates_directions T w h) y⟩

private theorem chart_region (T : Triangle) {w : E 3} (hw : ‖w‖ = 1)
    (h : ∀ i, 0 < height w (T.vertex i).val) (hT : region T ⊆ hemisphere w) :
    (fun p => (centralChart T w hw h p).val) '' region T =
      convexHull ℝ (range (fun i => (centralChart T w hw h (T.vertex i)).val)) := by
  rw [chart_hull T hw h]
  ext y
  rw [image_iff_lift T hw h hT, region_iff_coords]
  exact forall_congr' fun i => by
    rw [coords_liftSphere T hw h]
    exact mul_nonneg_iff_of_pos_left (coords_factor_pos T hw h y i)

private theorem chart_interior (T : Triangle) {w : E 3} (hw : ‖w‖ = 1)
    (h : ∀ i, 0 < height w (T.vertex i).val) (hT : region T ⊆ hemisphere w) :
    (fun p => (centralChart T w hw h p).val) '' SphericalTriangleSpecs.interior T =
      _root_.interior (convexHull ℝ (range (fun i => (centralChart T w hw h (T.vertex i)).val))) := by
  have hI : SphericalTriangleSpecs.interior T ⊆ region T := by
    rintro p ⟨a, ha, hp⟩
    exact ⟨a, fun i => (ha i).le, hp⟩
  rw [chart_hull_interior T hw h]
  ext y
  rw [image_iff_lift T hw h (hI.trans hT), interior_iff_coords]
  exact forall_congr' fun i => by
    rw [coords_liftSphere T hw h]
    exact mul_pos_iff_of_pos_left (coords_factor_pos T hw h y i)

private theorem sum_three_cyclic {V : Type*} [AddCommMonoid V] (f : Fin 3 → V) (i : Fin 3) :
    ∑ j, f j = f i + f (i + 1) + f (i + 2) := by
  rw [Fin.sum_univ_three]
  fin_cases i
  · change f 0 + f 1 + f 2 = f 0 + f 1 + f 2
    ac_rfl
  · change f 0 + f 1 + f 2 = f 1 + f 2 + f 0
    ac_rfl
  · change f 0 + f 1 + f 2 = f 2 + f 0 + f 1
    ac_rfl

private theorem side_iff_coords (T : Triangle) (i : Fin 3) (p : Sphere 2) :
    p ∈ side T i ↔ (∀ j, 0 ≤ (vertexBasis T).coord j p.val) ∧
      (vertexBasis T).coord i p.val = 0 := by
  constructor
  · rintro ⟨a, b, ha, hb, hp⟩
    have hcoord (j : Fin 3) : (vertexBasis T).coord j p.val =
        (if j = i + 1 then a else 0) + (if j = i + 2 then b else 0) := by
      rw [hp, ← vertexBasis_apply, ← vertexBasis_apply]
      simp only [map_add, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_apply, smul_eq_mul]
      split <;> split <;> simp_all [eq_comm]
    exact ⟨fun j => by rw [hcoord]; positivity, by simp [hcoord,
      show i ≠ i + 1 by omega, show i ≠ i + 2 by omega]⟩
  · rintro ⟨hn, hz⟩
    refine ⟨_, _, hn (i + 1), hn (i + 2), ?_⟩
    have he := (vertexBasis T).sum_repr p.val
    change ∑ j, (vertexBasis T).coord j p.val • (vertexBasis T) j = p.val at he
    rw [sum_three_cyclic _ i, hz, zero_smul, zero_add] at he
    simpa only [vertexBasis_apply] using he.symm

private theorem chart_side (T : Triangle) {w : E 3} (hw : ‖w‖ = 1)
    (h : ∀ i, 0 < height w (T.vertex i).val) (hT : region T ⊆ hemisphere w) (i : Fin 3) :
    (fun p => (centralChart T w hw h p).val) '' side T i =
      segment ℝ (centralChart T w hw h (T.vertex (i + 1))).val
        (centralChart T w hw h (T.vertex (i + 2))).val := by
  let c := centralChart T w hw h
  let v := fun j => (c (T.vertex j)).val
  have hS : side T i ⊆ hemisphere w := fun p hp =>
    hT ((region_iff_coords T p).mpr ((side_iff_coords T i p).mp hp).1)
  ext y
  rw [image_iff_lift T hw h hS, side_iff_coords]
  have hn : (∀ j, 0 ≤ (vertexBasis T).coord j (liftSphere hw (directions_tangent T w h) y).val) ↔
      ∀ j, 0 ≤ barycentric T w j y := forall_congr' fun j => by
    rw [coords_liftSphere T hw h]
    exact mul_nonneg_iff_of_pos_left (coords_factor_pos T hw h y j)
  rw [hn, coords_liftSphere T hw h, mul_eq_zero,
    or_iff_right (coords_factor_pos T hw h y i).ne']
  constructor
  · rintro ⟨hy, hi⟩
    let b := fun j => barycentric T w j y
    have hb : ∑ j, b j = 1 := by
      change ∑ j, weight T w j (planeLift w (planeDirections T w) y) = 1
      rw [sum_weights, lift_height hw (directions_tangent T w h)]
    have hsum : ∑ j, b j • v j = y := by
      have hv (j) : v j = planeCoordinates T w (vertexLift T w j - w) := rfl
      simp_rw [hv, ← map_smul, ← map_sum, smul_sub, Finset.sum_sub_distrib,
        ← Finset.sum_smul, hb, one_smul]
      change planeCoordinates T w
        ((∑ j, weight T w j (planeLift w (planeDirections T w) y) • vertexLift T w j) - w) = _
      rw [reconstruct T w h]
      simpa [planeLift] using coordinates_directions T w h y
    change b i = 0 at hi
    rw [sum_three_cyclic _ i, hi, zero_add] at hb
    rw [sum_three_cyclic _ i, hi, zero_smul, zero_add] at hsum
    exact ⟨_, _, hy _, hy _, hb, hsum⟩
  · rintro ⟨a, b, ha, hb, hab, hy⟩
    change a • v (i + 1) + b • v (i + 2) = y at hy
    rw [← hy]
    have hval (j) : barycentric T w j (a • v (i + 1) + b • v (i + 2)) =
        a * (if j = i + 1 then 1 else 0) + b * (if j = i + 2 then 1 else 0) := by
      rw [← barycentric_vertex T hw h j (i + 1), ← barycentric_vertex T hw h j (i + 2)]
      change barycentric T w j (a • v (i + 1) + b • v (i + 2)) =
        a * barycentric T w j (v (i + 1)) + b * barycentric T w j (v (i + 2))
      rw [← show 1 - b = a by linarith, ← AffineMap.lineMap_apply_module,
        AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
      rfl
    refine ⟨fun j => ?_, ?_⟩
    · rw [hval]
      positivity
    · rw [hval]
      simp [show i ≠ i + 1 by omega, show i ≠ i + 2 by omega]


private theorem chart_edges_regular (T : Triangle) {w : E 3} (hw : ‖w‖ = 1)
    (h : ∀ i, 0 < height w (T.vertex i).val) :
    EdgeRegular T (centralChart T w hw h) := by
  intro i j hij
  let c := centralChart T w hw h
  let p := (T.vertex i).val
  let q := (T.vertex j).val
  let P := vertexLift T w i
  let Q := vertexLift T w j
  let x := fun t : ℝ => AffineMap.lineMap P Q t
  let f := fun t => ‖x t‖⁻¹
  let edge := fun t : ℝ => (c.symm (point (AffineMap.lineMap
    (c (T.vertex i)).val (c (T.vertex j)).val t))).val
  change (∀ t ∈ Icc (0 : ℝ) 1, ∃ v ≠ 0, HasDerivAt edge v t) ∧
    ∃ k : ℝ, 0 < k ∧ HasDerivAt edge (k • sideTangent T i j) 0
  have hlift : ∀ t, planeLift w (planeDirections T w)
      (AffineMap.lineMap (c (T.vertex i)).val (c (T.vertex j)).val t) = x t := by
    intro t
    let F : Plane →ᵃ[ℝ] E 3 :=
      { toFun := planeLift w (planeDirections T w)
        linear := (planeDirections T w).toLinearMap
        map_vadd' := by intro p v; simp [planeLift, add_left_comm] }
    change F (AffineMap.lineMap (c (T.vertex i)).val (c (T.vertex j)).val t) = _
    rw [AffineMap.apply_lineMap]
    change AffineMap.lineMap (planeLift w (planeDirections T w) (c (T.vertex i)).val)
      (planeLift w (planeDirections T w) (c (T.vertex j)).val) t = _
    rw [new_planar_vertex T hw h, new_planar_vertex T hw h]
  have hedge : edge = fun t => f t • x t := by
    funext t
    change SphereChartSpecs.normalize (planeLift w (planeDirections T w)
      (AffineMap.lineMap (c (T.vertex i)).val (c (T.vertex j)).val t)) = _
    rw [hlift]
    rfl
  have hheight (t : ℝ) : height w (x t) = 1 := by
    rw [← hlift]
    exact lift_height hw (directions_tangent T w h) _
  have hx0 (t : ℝ) : x t ≠ 0 := fun he => by simpa [he] using hheight t
  have hfpos (t : ℝ) : 0 < f t := inv_pos.mpr (norm_pos_iff.mpr (hx0 t))
  have hxd (t : ℝ) : HasDerivAt x (Q - P) t := by
    simpa [x, AffineMap.lineMap_apply_module'] using
      (((hasDerivAt_id t).smul_const (Q - P)).add_const P)
  have hfd (t : ℝ) : DifferentiableAt ℝ f t := by
    have hd := (hxd t).differentiableAt
    exact (hd.norm ℝ (hx0 t)).inv (norm_ne_zero_iff.mpr (hx0 t))
  have hed (t : ℝ) : HasDerivAt edge (f t • (Q - P) + deriv f t • x t) t := by
    rw [hedge]
    exact (hfd t).hasDerivAt.smul (hxd t)
  have hdir : Q - P ≠ 0 := by
    intro he
    have hh := congrArg (weight T w i) (sub_eq_zero.mp he)
    simp [P, Q, weight_vertexLift T w h, hij] at hh
  constructor
  · intro t _
    refine ⟨_, ?_, hed t⟩
    intro he
    have hh := congrArg (height w) he
    have hh' : height w (Q - P) = 0 := by
      simp [P, Q, height_vertexLift T w h]
    simp [hh', hheight] at hh
    exact hdir ((smul_eq_zero.mp (by simpa [hh] using he)).resolve_left (hfpos t).ne')
  · let a := (deriv f 0 - f 0) * (height w p)⁻¹
    let b := f 0 * (height w q)⁻¹
    have hb : 0 < b := mul_pos (hfpos 0) (inv_pos.mpr (h j))
    have hx : x 0 = P := AffineMap.lineMap_apply_zero P Q
    have hv : HasDerivAt edge (a • p + b • q) 0 := by
      convert hed 0 using 1
      rw [hx]
      dsimp only [a, b, P, Q, vertexLift, p, q]
      module
    have hnorm (t : ℝ) : ‖edge t‖ ^ 2 = 1 := by
      change ‖(c.symm (point _)).val‖ ^ 2 = 1
      rw [unit_norm, one_pow]
    have horth₀ : ⟪edge 0, a • p + b • q⟫ = 0 := by
      have hd := hv.norm_sq
      have hd0 : HasDerivAt (fun t => ‖edge t‖ ^ 2) 0 0 := by
        simpa only [hnorm] using (hasDerivAt_const (0 : ℝ) (1 : ℝ))
      have hzero := hd.unique hd0
      linarith
    have hstart : edge 0 = p := by
      change (c.symm (point (AffineMap.lineMap
        (c (T.vertex i)).val (c (T.vertex j)).val 0))).val = p
      rw [AffineMap.lineMap_apply_zero]
      exact congrArg Subtype.val (c.left_inv (show T.vertex i ∈ c.source from h i))
    have hp : ⟪p, p⟫ = 1 := pole_dot (unit_norm (T.vertex i))
    rw [hstart, inner_add_right, real_inner_smul_right, real_inner_smul_right, hp, mul_one]
      at horth₀
    have ha : a = -(b * ⟪p, q⟫) := by linarith
    have hv' : HasDerivAt edge (b • sideProjection T i j) 0 := by
      convert hv using 1
      rw [ha]
      change b • (q - ⟪p, q⟫ • p) = _
      module
    have hs : ‖sideProjection T i j‖ ≠ 0 := by
      intro he
      have ht := (SphericalTriangle.sideTangent_unit T i j hij).2
      simp [sideTangent, he] at ht
    refine ⟨b * ‖sideProjection T i j‖, mul_pos hb (lt_of_le_of_ne (norm_nonneg _) hs.symm), ?_⟩
    simpa [sideTangent, smul_smul, mul_assoc, mul_inv_cancel₀ hs] using hv'

/-- The corner angle computed from the two straight-edge lifts in the induced metric. -/
theorem edge_corner_angle (T : Triangle) (c : Chart) (he : EdgeRegular T c) (i : Fin 3) :
    let u := deriv (fun t : ℝ => (c.symm (point (AffineMap.lineMap
      (c (T.vertex i)).val (c (T.vertex (i + 1))).val t))).val) 0
    let v := deriv (fun t : ℝ => (c.symm (point (AffineMap.lineMap
      (c (T.vertex i)).val (c (T.vertex (i + 2))).val t))).val) 0
    Real.arccos (sphereDot (n := 2) u v / (‖u‖ * ‖v‖)) = angle T i := by
  have h₁ : i ≠ i + 1 := by omega
  have h₂ : i ≠ i + 2 := by omega
  obtain ⟨a, ha, hd₁⟩ := (he i (i + 1) h₁).2
  obtain ⟨b, hb, hd₂⟩ := (he i (i + 2) h₂).2
  dsimp only
  rw [hd₁.deriv, hd₂.deriv]
  unfold angle sphereDot
  rw [real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul,
    (SphericalTriangle.sideTangent_unit T i (i + 1) h₁).2,
    (SphericalTriangle.sideTangent_unit T i (i + 2) h₂).2,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ha, abs_of_pos hb,
    mul_one, mul_one]
  congr 1
  field_simp

theorem exists_chart : SphereChartSpecs.Expected.exists_chartType := by
  intro T
  obtain ⟨w, hw, h, hT⟩ := SphericalSides.open_hemisphere T
  refine ⟨w, _, _, _, centralChart_spec T w hw h hT, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact chart_vertices_independent T hw h
  · exact chart_region T hw h hT
  · exact chart_interior T hw h hT
  · exact chart_side T hw h hT
  · exact chart_edges_regular T hw h


open P202.SpaceFormData (SphericalModel greatCircle)
open P202.MetricData (tangentNorm pairing)
open P202.GeodesicData (Phase)
open JointGeometry.RoundModelSpecs (IsRound)

/-- The concrete spherical realization whose atlas was used for central projection. -/
theorem standard_unit_sphere_isRound :
    IsRound (sphericalModel 2 1 zero_lt_one) := by
  let B := sphericalModel 2 1 zero_lt_one
  have hB := spherical_conclusion (n := 2) le_rfl zero_lt_one B
  have hnorm (p : Sphere 2) (v : SmoothManifolds.TangentData.TangentSpace B.manifold p) :
      tangentNorm B.metric p v = ‖B.ambientVector p v‖ :=
    spherical_model_norm B p v
  have hpair (p : Sphere 2) (v : SmoothManifolds.TangentData.TangentSpace B.manifold p) :
      pairing B.metric p v v = ‖B.ambientVector p v‖ ^ 2 := by
    rw [← hnorm, P202.Geometry.SmoothMetrics.tangentNorm_sq]
  have hunit (p : Sphere 2) (v : SmoothManifolds.TangentData.TangentSpace B.manifold p)
      (hv : ‖B.ambientVector p v‖ = 1) :=
    hB.2.2.2.2.2 p v ((hnorm p v).trans hv)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [sphereMetric, one_pow, inv_one] using hB.2.2.2.1
  · intro p e
    change (∃! v, B.ambientVector p v = e) ↔ ⟪p.val, e⟫ = 0
    rw [← B.tangent_range p e]
    exact ⟨fun ⟨v, hv, _⟩ => ⟨v, hv⟩, fun ⟨v, hv⟩ =>
      ⟨v, hv, fun u hu => ambientLinear_injective B p (hu.trans hv.symm)⟩⟩
  · obtain ⟨F, hF⟩ := P202.Geometry.ExponentialNormalCoordinates.family_exists B.manifold B.connection
    intro p q
    simpa only [sphereMetric, lengthDistance, sphereDot, one_pow, div_one, one_mul] using
      P202.Geometry.ModelPolarDomains.spherical_distance_arccos zero_lt_one B hB F hF p q
  · intro γ hγ
    have hs := hγ.2.2 0 (mem_univ 0)
    change pairing B.metric (γ 0).1 (γ 0).2 (γ 0).2 = 1 at hs
    rw [hpair] at hs
    have he : ‖B.ambientVector (γ 0).1 (γ 0).2‖ = 1 := by
      nlinarith [norm_nonneg (B.ambientVector (γ 0).1 (γ 0).2)]
    obtain ⟨g, hg, hgf⟩ := hunit (γ 0).1 (γ 0).2 he
    refine ⟨spherical_model_tangent B _ _, he, fun t => ?_⟩
    have hut := (hg.2.2.2 D13Unified.OpenTimeInterval.whole γ
      (mem_univ 0) rfl hγ.2.1).2 (mem_univ t)
    simpa only [greatCircle, div_one, one_mul] using
      (congrArg (fun z : Phase B.manifold => z.1.val) hut).symm.trans (hgf t).1
  · intro p e hep he
    obtain ⟨v, hv⟩ := (B.tangent_range p e).mpr hep
    change B.ambientVector p v = e at hv
    obtain ⟨g, hg, hgf⟩ := hunit p v (by rw [hv, he])
    refine ⟨v, g, hv, hg.2.1, ⟨B.leviCivita, hg.2.2.1, fun t _ => ?_⟩, fun t => ?_⟩
    · change pairing B.metric (g t).1 (g t).2 (g t).2 = 1
      rw [← P202.Geometry.SmoothMetrics.tangentNorm_sq, (hgf t).2.2, one_pow]
    · simpa only [greatCircle, div_one, one_mul, hv] using (hgf t).1


open SmoothManifolds.TangentData SmoothManifolds.DifferentialData
  SmoothManifolds.OrientationData SmoothManifolds.OrientationResults SmoothManifolds.TangentBundleData
open SmoothManifolds.ProjectiveOrientationData (ambientDeterminant)
open scoped Topology
open Filter

set_option maxHeartbeats 1000000
private abbrev standardSphere := sphericalModel 2 1 zero_lt_one
private abbrev S := standardSphere.manifold

private def normalFunctional (p : Sphere 2) : DeterminantLine S p →ₗ[ℝ] ℝ :=
  SmoothManifolds.ProjectiveOrientations.radialFunctional
    ((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap.comp (ambientLinear standardSphere p))
    (WithLp.ofLp p.val)

private theorem normalFunctional_pair (p : Sphere 2) (u v : TangentSpace S p) :
    normalFunctional p (exteriorPower.ιMulti ℝ 2 ![u, v]) =
      ambientDet p.val (standardSphere.ambientVector p u) (standardSphere.ambientVector p v) := by
  rw [normalFunctional, SmoothManifolds.ProjectiveOrientations.radialFunctional_apply,
    SmoothManifolds.ProjectiveOrientations.normalWedge_decomposable,
    SmoothManifolds.ProjectiveOrientations.ambientDeterminant_decomposable]
  congr 1
  ext i j
  fin_cases i <;> rfl

private def chartFrame (K : FiberCoordinates S) (c : Chart)
    (hc : c ∈ S.smoothStructure.val) (p : c.source) (j : Fin 2) : TangentSpace S p.val :=
  (K.equiv c hc p.val p.property).symm ((Pi.basisFun ℝ (Fin 2)) j)

private theorem normalFunctional_coordinateVector (K : FiberCoordinates S) (c : Chart)
    (hc : c ∈ S.smoothStructure.val) (p : c.source) :
    normalFunctional p.val (coordinateVector K c hc p) =
      ambientDet p.val.val (standardSphere.ambientVector p.val (chartFrame K c hc p 0))
        (standardSphere.ambientVector p.val (chartFrame K c hc p 1)) := by
  rw [← normalFunctional_pair]
  rfl

private theorem radial_det_algebra (p : E 3) (hp : ‖p‖ = 1) (t : Fin 2 → E 3)
    (hli : LinearIndependent ℝ t) (ht : ∀ j, height p (t j) = 0) :
    ambientDet p (t 0) (t 1) ≠ 0 := by
  have hs : Submodule.span ℝ (range t) ≤ LinearMap.ker (height p).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact ht j
  have hnot : p ∉ Submodule.span ℝ (range t) := by
    intro hm
    have hz : height p p = 0 := hs hm
    have hone : height p p = 1 := pole_dot hp
    rw [hone] at hz
    exact one_ne_zero hz
  have hind := hli.finCons hnot
  let C := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap
  let W := C ∘ Fin.cons p t
  have hW : LinearIndependent ℝ W := hind.map' C (LinearMap.ker_eq_bot.mpr
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).injective)
  have hspan := hW.span_eq_top_of_card_eq_finrank (by simp :
    Fintype.card (Fin 3) = Module.finrank ℝ (Fin 3 → ℝ))
  have hd := ((Module.Basis.is_basis_iff_det (Pi.basisFun ℝ (Fin 3))).mp ⟨hW, hspan⟩).ne_zero
  rw [Pi.basisFun_det_apply] at hd
  have he : W = fun i : Fin 3 => WithLp.ofLp (![p, t 0, t 1] i) := by
    funext i
    fin_cases i <;> rfl
  rw [he] at hd
  exact hd

private theorem ambient_frame_det_ne_zero
    {A : P202.SpaceFormData.EuclideanModel 3} (B : SphericalModel 2 1 A) (p : Sphere 2)
    (e : TangentSpace B.manifold p ≃ₗ[ℝ] Plane) :
    ambientDet p.val (B.ambientVector p (e.symm ((Pi.basisFun ℝ (Fin 2)) 0)))
      (B.ambientVector p (e.symm ((Pi.basisFun ℝ (Fin 2)) 1))) ≠ 0 := by
  let D : Plane →ₗ[ℝ] E 3 := (ambientLinear B p).comp e.symm.toLinearMap
  have hD : Function.Injective D := (ambientLinear_injective B p).comp e.symm.injective
  let t : Fin 2 → E 3 := D ∘ Pi.basisFun ℝ (Fin 2)
  have ht : LinearIndependent ℝ t :=
    (Pi.basisFun ℝ (Fin 2)).linearIndependent.map' D (LinearMap.ker_eq_bot.mpr hD)
  have hz (j : Fin 2) : height p.val (t j) = 0 :=
    spherical_model_tangent B p (e.symm ((Pi.basisFun ℝ (Fin 2)) j))
  exact radial_det_algebra p.val (unit_norm p) t ht hz

private theorem frame_det_ne_zero (K : FiberCoordinates S) (c : Chart)
    (hc : c ∈ S.smoothStructure.val) (p : c.source) :
    normalFunctional p.val (coordinateVector K c hc p) ≠ 0 := by
  rw [normalFunctional_coordinateVector]
  exact ambient_frame_det_ne_zero standardSphere p.val (K.equiv c hc p.val p.property)

private theorem normalFunctional_ne_zero (p : Sphere 2) : normalFunctional p ≠ 0 := by
  obtain ⟨K⟩ := SmoothManifolds.TangentBundle.fiberCoordinates_exists S
  obtain ⟨c, hc, hp⟩ := S.smoothStructure.property.1.1 p
  intro he
  exact frame_det_ne_zero K c hc ⟨p, hp⟩ (by rw [he, LinearMap.zero_apply])


private theorem frame_det_continuous (K : FiberCoordinates S) (c : Chart)
    (hc : c ∈ S.smoothStructure.val) :
    Continuous (fun p : c.source => normalFunctional p.val (coordinateVector K c hc p)) := by
  rw [continuous_iff_continuousAt]
  intro p
  let d := euclideanChart 3
  have hd : d ∈ (euclideanManifold 3).smoothStructure.val := euclideanChart_mem 3
  have hds (x : E 3) : x ∈ d.source := by simp [d]
  have hf := standardSphere.inclusion.smooth
  obtain ⟨U, hU, hpU, H, hH, hrep⟩ := (hf p.val).2 c hc d hd p.property (hds p.val.val)
  let atPoint : c.source → Plane := fun q => (c q.val).val
  have hat : Continuous atPoint := continuous_subtype_val.comp
    (c.continuousOn.comp_continuous continuous_subtype_val (fun q => q.property))
  let out := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
  let V (q : c.source) (j : Fin 2) := out (fderiv ℝ H (atPoint q) ((Pi.basisFun ℝ (Fin 2)) j))
  have hV (j : Fin 2) : ContinuousAt (fun q => V q j) p := by
    have hD := hH.continuousOn_fderiv_of_isOpen hU (by simp)
    have hp' : atPoint p ∈ U := hpU
    exact out.continuous.continuousAt.comp
      (((hD (atPoint p) hp').continuousAt (hU.mem_nhds hp')).comp hat.continuousAt |>.clm_apply
        continuousAt_const)
  have hlocal : ∀ᶠ q in 𝓝 p, ∀ j : Fin 2,
      standardSphere.ambientVector q.val (chartFrame K c hc q j) = V q j := by
    filter_upwards [hat.continuousAt (hU.mem_nhds hpU),
      hrep.eventually_nhds.filter_mono continuous_subtype_val.continuousAt] with q hq hqrep j
    let G := (P202.MetricData.tangentStructure (euclideanManifold 3)).fiberCoordinates
    let L := standardSphere.inclusion.differential q.val
    have hh := SmoothManifolds.differential_jacobian S (euclideanManifold 3) Subtype.val
      hf q.val L (standardSphere.inclusion.isDifferential q.val) c d hc hd q.property (hds q.val.val)
      (K.equiv c hc q.val q.property) (G.equiv d hd q.val.val (hds q.val.val))
      (K.isCoordinates c hc q.val q.property) (G.isCoordinates d hd q.val.val (hds q.val.val))
      U H hU hq hH hqrep (chartFrame K c hc q j)
    change out (G.equiv d hd q.val.val (hds q.val.val) (L (chartFrame K c hc q j))) = _
    refine (congrArg out hh).trans ?_
    dsimp only [chartFrame, V, atPoint]
    rw [LinearEquiv.apply_symm_apply]
  let g (q : c.source) := ambientDet q.val.val (V q 0) (V q 1)
  have hg : ContinuousAt g p := by
    have hx : ContinuousAt (fun q : c.source => q.val.val) p :=
      (continuous_subtype_val.comp continuous_subtype_val).continuousAt
    have hm : ContinuousAt (fun q : c.source => fun i j : Fin 3 =>
        (![q.val.val, V q 0, V q 1] i) j) p := by
      apply continuousAt_pi.2
      intro i
      apply continuousAt_pi.2
      intro j
      have hproj (x : E 3) : ContinuousAt (fun y : E 3 => y j) x :=
        (EuclideanSpace.proj j).continuous.continuousAt
      fin_cases i
      · exact (hproj _).comp hx
      · exact (hproj _).comp (hV 0)
      · exact (hproj _).comp (hV 1)
    exact (continuous_id.matrix_det.continuousAt).comp hm
  apply hg.congr
  filter_upwards [hlocal] with q hq
  rw [normalFunctional_coordinateVector, hq, hq]

private theorem signed_ray_exists (s : ℝ) (hs : s ≠ 0) (p : Sphere 2) :
    ∃! r : DeterminantRay S p, ∀ η, IsPositive r η ↔ 0 < s * normalFunctional p η := by
  let _ := (SmoothManifolds.tangent_dimension S p).1
  apply exists_unique_positive_ray (determinant_finrank S p) (s • normalFunctional p)
  exact smul_ne_zero hs (normalFunctional_ne_zero p)

private def normalRay (s : ℝ) (hs : s ≠ 0) : RayField S :=
  fun p => (signed_ray_exists s hs p).choose

private theorem normalRay_positive (s : ℝ) (hs : s ≠ 0) (p : Sphere 2)
    (η : DeterminantLine S p) : IsPositive (normalRay s hs p) η ↔
      0 < s * normalFunctional p η :=
  (signed_ray_exists s hs p).choose_spec.1 η

private theorem continuous_ray_of_coordinate_sign
    {M : Type} [TopologicalSpace M] {S₀ : SmoothManifold 2 .euclidean M}
    (r : RayField S₀) (D : ∀ p : M, DeterminantLine S₀ p →ₗ[ℝ] ℝ)
    (hpos : ∀ p η, IsPositive (r p) η ↔ 0 < D p η)
    (hcont : ∀ (K : FiberCoordinates S₀) (c : ModelChart 2 .euclidean M)
      (hc : c ∈ S₀.smoothStructure.val),
      Continuous (fun q : c.source => D q.val (coordinateVector K c hc q)))
    (hnz : ∀ (K : FiberCoordinates S₀) (c : ModelChart 2 .euclidean M)
      (hc : c ∈ S₀.smoothStructure.val) (q : c.source),
      D q.val (coordinateVector K c hc q) ≠ 0) :
    IsContinuousRayField r := by
  intro K c hc
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro p
  let a := fun q : c.source => D q.val (coordinateVector K c hc q)
  have ha : Continuous a := hcont K c hc
  have hsign (q : c.source) (b : Bool) (hb : 0 < signValue b * a q) :
      Module.Ray.map (determinantCoordinates K c hc q) (r q.val) =
        standardRayEquiv 2 b := by
    have hp : IsPositive (r q.val) (signValue b • coordinateVector K c hc q) := by
      rw [hpos, map_smul, smul_eq_mul]
      exact hb
    have hq : r q.val = coordinateRayEquiv K c hc q b := by
      rw [coordinateRayEquiv_apply]
      exact hp.choose_spec.symm
    rw [hq, map_coordinateRayEquiv]
  rcases lt_or_gt_of_ne (hnz K c hc p) with hneg | hpositive
  · have hv := ha.continuousAt.eventually_lt continuousAt_const hneg
    filter_upwards [hv] with q hq
    have hp' : 0 < signValue false * a p := by simpa [signValue] using hneg
    have hq' : 0 < signValue false * a q := by simpa [signValue] using hq
    rw [hsign q false hq', hsign p false hp']
  · have hv := continuousAt_const.eventually_lt ha.continuousAt hpositive
    filter_upwards [hv] with q hq
    have hp' : 0 < signValue true * a p := by simpa [signValue] using hpositive
    have hq' : 0 < signValue true * a q := by simpa [signValue] using hq
    rw [hsign q true hq', hsign p true hp']

private theorem normalRay_continuous (s : ℝ) (hs : s ≠ 0) :
    IsContinuousRayField (normalRay s hs) :=
  continuous_ray_of_coordinate_sign (normalRay s hs) (fun p => s • normalFunctional p)
    (normalRay_positive s hs)
    (fun K c hc => continuous_const.mul (frame_det_continuous K c hc))
    (fun K c hc q => mul_ne_zero hs (frame_det_ne_zero K c hc q))

private theorem whole_target_positive (c : Chart) (hc : c ∈ S.smoothStructure.val)
    (ht : c.target = univ) : OutwardPositive standardSphere c hc := by
  let K := (P202.VolumeData.cotangentBundle S).tangent.fiberCoordinates
  let g := fun p : c.source => normalFunctional p.val (coordinateVector K c hc p)
  let f := fun y : Plane => (⟨c.symm (point y), c.map_target (ht ▸ mem_univ _)⟩ : c.source)
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    have h : Continuous c.symm := continuousOn_univ.mp (ht ▸ c.continuousOn_symm)
    exact h.comp (continuous_id.subtype_mk _)
  have hgc : Continuous (g ∘ f) := (frame_det_continuous K c hc).comp hf
  have hgn (y : Plane) (_ : y ∈ univ) : (g ∘ f) y ≠ 0 := frame_det_ne_zero K c hc (f y)
  have hs : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ p, 0 < s * g p := by
    have hsurj : Function.Surjective f := by
      intro p
      refine ⟨(c p.val).val, Subtype.ext ?_⟩
      exact c.left_inv p.property
    rcases isPreconnected_univ.mapsTo_Ioi_or_Iio hgc.continuousOn hgn with hpos | hneg
    · exact ⟨1, Or.inl rfl, fun p => by
        obtain ⟨y, rfl⟩ := hsurj p
        simpa using hpos (mem_univ y)⟩
    · exact ⟨-1, Or.inr rfl, fun p => by
        obtain ⟨y, rfl⟩ := hsurj p
        simpa using hneg (mem_univ y)⟩
  obtain ⟨s, hs, hp⟩ := hs
  have hsn : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  refine ⟨s, ⟨normalRay s hsn, normalRay_continuous s hsn⟩, hs, ?_, ?_⟩
  · intro p u v
    change IsPositive (normalRay s hsn p) (exteriorPower.ιMulti ℝ 2 ![u, v]) ↔ _
    exact (normalRay_positive s hsn p _).trans (by rw [normalFunctional_pair])
  · intro p
    exact (normalRay_positive s hsn _ _).mpr (hp p)

theorem exists_round_chart : SphereChartSpecs.Expected.exists_round_chartType := by
  refine ⟨_, standardSphere, standard_unit_sphere_isRound, ?_⟩
  intro T
  obtain ⟨w, hw, h, hT⟩ := SphericalSides.open_hemisphere T
  let c := centralChart T w hw h
  have hc : c ∈ S.smoothStructure.val := centralChart_mem T hw h
  refine ⟨w, _, _, c, hc, whole_target_positive c hc rfl, centralChart_spec T w hw h hT,
    ⟨chart_vertices_independent T hw h, chart_region T hw h hT, chart_interior T hw h hT,
      chart_side T hw h hT⟩, chart_edges_regular T hw h, ?_⟩
  exact SphericalSides.side_is_minor_arc standard_unit_sphere_isRound T

end JointGeometry.SphereChart

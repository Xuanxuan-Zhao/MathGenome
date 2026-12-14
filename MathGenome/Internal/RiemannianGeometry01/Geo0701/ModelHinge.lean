import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ModelHinge
import MathGenome.Internal.RiemannianGeometry01.Geo0701.ModelIdentities
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.ModelPolarDomains

import MathGenome.Internal.RiemannianGeometry01.Geo0701.ModelRadius
set_option autoImplicit false

noncomputable section

namespace Geo0701.ModelHinge

open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.MaximalFlowData
open P202.SpaceFormData P202.HyperboloidData P202.ExponentialData P202.ModelPolarData
  P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.GeodesicData
open P202.Geometry
open Specs.Geo0701.ModelHinge

universe u

section Rays

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
  {g : RiemannianMetric S} {C : Connection (tangentBundle S)} {p : M}
  {v : TangentSpace S p} {q : ℝ → Phase S}

private theorem unit_initial (hq : IsUnitRay g C p v q) : tangentNorm g p v = 1 := by
  have h := hq.2.2 0
  rwa [hq.1] at h

private theorem unit_pairing {v : TangentSpace S p} (hv : tangentNorm g p v = 1) :
    pairing g p v v = 1 := by
  rw [← SmoothMetrics.tangentNorm_sq, hv, one_pow]

private theorem cos_angle {v w : TangentSpace S p}
    (hv : tangentNorm g p v = 1) (hw : tangentNorm g p w = 1) :
    Real.cos (Real.arccos (pairing g p v w)) = pairing g p v w := by
  have h := NormalMinimality.abs_pairing_le g p v w
  rw [hv, hw, mul_one, abs_le] at h
  exact Real.cos_arccos h.1 h.2

private theorem directions (hn : 2 ≤ n) (g : RiemannianMetric S) (p : M) {β : ℝ}
    (hβ : β ∈ Set.Icc 0 Real.pi) :
    ∃ v w : TangentSpace S p,
      tangentNorm g p v = 1 ∧ tangentNorm g p w = 1 ∧
        Real.arccos (pairing g p v w) = β := by
  obtain ⟨e, he⟩ := ExponentialNormalCoordinates.orthonormal_coordinates_exist g p
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by
    intro h
    have hval : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  let x := e.symm (Pi.single i 1)
  let y := e.symm (Pi.single j 1)
  have hxx : g.form p x x = 1 := by simpa [x, pairing] using he i i
  have hyy : g.form p y y = 1 := by simpa [y, pairing] using he j j
  have hxy : g.form p x y = 0 := by simpa [x, y, pairing, hij] using he i j
  have hyx : g.form p y x = 0 := by simpa [x, y, pairing, hij.symm] using he j i
  let z := Real.cos β • x + Real.sin β • y
  have hzz : g.form p z z = 1 := by
    simp only [z, LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_right,
      LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, hxx, hyy, hxy, hyx]
    nlinarith [Real.sin_sq_add_cos_sq β]
  have hxz : g.form p x z = Real.cos β := by
    simp [z, LinearMap.BilinForm.add_right, hxx, hxy]
  refine ⟨x, z, ?_, ?_, ?_⟩
  · simp [tangentNorm, pairing, hxx]
  · simp [tangentNorm, pairing, hzz]
  · simpa only [pairing, hxz] using Real.arccos_cos hβ.1 hβ.2

private theorem rays_exist (hn : 2 ≤ n) (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)) (p : M)
    (hray : ∀ v, tangentNorm g p v = 1 → ∃ q, IsUnitRay g C p v q)
    (β : ℝ) (hβ : β ∈ Set.Icc 0 Real.pi) :
    ∃ (u v : TangentSpace S p) (q r : ℝ → Phase S),
      IsUnitRay g C p u q ∧ IsUnitRay g C p v r ∧ Real.arccos (pairing g p u v) = β := by
  obtain ⟨u, v, hu, hv, hangle⟩ := directions hn g p hβ
  obtain ⟨q, hq⟩ := hray u hu
  obtain ⟨r, hr⟩ := hray v hv
  exact ⟨u, v, q, r, hq, hr, hangle⟩

private theorem ray_endpoint {F : CurveFamily (Phase S)} (hF : IsMaximalFamily S C F)
    (hq : IsUnitRay g C p v q) (t : ℝ) :
    fiberExponential F p (t • v) = (q t).1 := by
  have hm := (hF ⟨p, v⟩).2.2.2 D13Unified.OpenTimeInterval.whole q
    (by trivial) hq.1 hq.2.1
  exact (ExponentialNormalCoordinates.radial_identity_at C F hF p v t (hm.1 (by trivial))).2.trans
    (congrArg Sigma.fst (hm.2 (x := t) (by trivial)))

private theorem ray_of_maximal (h : IsMaximalThrough S C ⟨p, v⟩
    D13Unified.OpenTimeInterval.whole q)
    (hs : ∀ t, tangentNorm g (q t).1 (q t).2 = 1) :
    IsUnitRay g C p v q :=
  ⟨h.2.1, h.2.2.1, hs⟩

end Rays

theorem euclidean_conditional : euclideanType := by
  intro n hn G hG
  obtain ⟨F, hF⟩ := ExponentialNormalCoordinates.family_exists G.manifold G.connection
  have hnorm (p : E n) (v : TangentSpace G.manifold p) :
      tangentNorm G.metric p v = ‖G.coordinates p v‖ :=
    EuclideanSphericalModels.euclidean_model_norm G p v
  have hdist (p q : E n) : modelDistance G.metric p q = ‖q - p‖ := by
    let w := (G.coordinates p).symm (q - p)
    have h := (ModelPolarDomains.euclidean_formula n G hG F hF p w).2
    have he : fiberExponential F p w = q := by
      simpa [line, w, add_comm] using h
    calc
      modelDistance G.metric p q = modelDistance G.metric p (fiberExponential F p w) :=
        congrArg (modelDistance G.metric p) he.symm
      _ = tangentNorm G.metric p w := ModelPolarDomains.euclidean_distance n G hG F hF p w
      _ = ‖q - p‖ := by simp [hnorm, w]
  have hpoint {p : E n} {v : TangentSpace G.manifold p} {q : ℝ → Phase G.manifold}
      (hq : IsUnitRay G.metric G.connection p v q) (t : ℝ) :
      (q t).1 = line p (G.coordinates p v) t := by
    rw [← ray_endpoint hF hq t, (ModelPolarDomains.euclidean_formula n G hG F hF p _).2]
    simp [line]
  intro p
  refine ⟨rays_exist hn G.metric G.connection p ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨q, hq, hformula⟩ := hG.2.2.2.2 p v
    exact ⟨q, ray_of_maximal hq (fun t => (hformula t).2.2.trans ((hnorm p v).symm.trans hv))⟩
  · intro u q hq a ha
    rw [← ray_endpoint hF hq a, ModelPolarDomains.euclidean_distance n G hG F hF p _,
      SmoothMetrics.tangentNorm_smul, unit_initial hq, mul_one, abs_of_pos ha.1]
  · intro u v q r hq hr a ha d hd
    rw [CosineLaw, ite_eq_left rfl, hdist, hpoint hq, hpoint hr, line, line,
      add_sub_add_left_eq_sub, norm_sub_sq_real, norm_smul, norm_smul,
      ← hnorm, ← hnorm, unit_initial hr, unit_initial hq, mul_one, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hd.1, abs_of_pos ha.1,
      real_inner_smul_left, real_inner_smul_right,
      cos_angle (unit_initial hq) (unit_initial hr),
      G.metric_standard, real_inner_comm (G.coordinates p u) (G.coordinates p v)]
    ring

private theorem derivative_s (k t : ℝ) :
    deriv (Specs.Geo0701.ModelFunctions.sValue k) t =
      P202.ConstantCurvaturePolarData.c k t :=
  (Geo0701.ModelIdentities.hasDerivAt_s k t).deriv

theorem spherical_conditional (radius : Specs.Geo0701.ModelRadius.sphericalType) :
    sphericalType := by
  intro n hn k hk R A B hB
  have hR : 0 < R := inv_pos.mpr (Real.sqrt_pos.mpr hk)
  have hR0 : R ≠ 0 := ne_of_gt hR
  have hcoef : k * R ^ 2 = 1 := by
    dsimp [R]
    rw [inv_pow, Real.sq_sqrt hk.le, mul_inv_cancel₀ hk.ne']
  have hc (t : ℝ) : deriv (Specs.Geo0701.ModelFunctions.sValue k) t =
      Real.cos (t / R) := by
    rw [derivative_s, P202.ConstantCurvaturePolarData.c, ite_eq_left hk]
    simp [R, mul_comm]
  have hs (t : ℝ) : Specs.Geo0701.ModelFunctions.sValue k t = R * Real.sin (t / R) := by
    change P202.ConstantCurvaturePolarData.s k t = _
    rw [P202.ConstantCurvaturePolarData.s, ite_eq_left hk]
    simp [R, div_eq_mul_inv, mul_comm]
  obtain ⟨hball, hdist⟩ := radius n hn R hR A B hB
  obtain ⟨F, hF⟩ := ExponentialNormalCoordinates.family_exists B.manifold B.connection
  have hpoint {p : Sphere n R} {v : TangentSpace B.manifold p} {q : ℝ → Phase B.manifold}
      (hq : IsUnitRay B.metric B.connection p v q) (t : ℝ) :
      (q t).1.val = greatCircle R p.val (B.ambientVector p v) t := by
    rw [← ray_endpoint hF hq t]
    exact ModelPolarDomains.spherical_unit_exponential B hB F hF p v (unit_initial hq) t
  intro p
  refine ⟨rays_exist hn B.metric B.connection p ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨q, hq, hformula⟩ := hB.2.2.2.2.2 p v hv
    exact ⟨q, ray_of_maximal hq (fun t => (hformula t).2.2)⟩
  · intro u q hq a ha
    have har : a < Real.pi * R := by
      simpa only [R, div_eq_mul_inv] using ha.2 hk
    rw [← ray_endpoint hF hq a]
    have hnorm : tangentNorm B.metric p (a • u) = a := by
      rw [SmoothMetrics.tangentNorm_smul, unit_initial hq, mul_one, abs_of_pos ha.1]
    have hle : tangentNorm B.metric p (a • u) ≤ Real.pi * R := hnorm.trans_le har.le
    exact (((hball.2 F hF p).2 (a • u)).mpr hle).trans hnorm
  · intro u v q r hq hr a _ d _
    have hnorm (x : Sphere n R) : ‖x.val‖ = R := mem_sphere_zero_iff_norm.mp x.property
    have hpp : inner ℝ p.val p.val = R ^ 2 := by rw [real_inner_self_eq_norm_sq, hnorm]
    have htan (w : TangentSpace B.manifold p) : inner ℝ p.val (B.ambientVector p w) = 0 :=
      (B.tangent_range p _).mp ⟨w, rfl⟩
    have htan' : inner ℝ (B.ambientVector p u) p.val = 0 :=
      (real_inner_comm p.val (B.ambientVector p u)).trans (htan u)
    have hpair : inner ℝ (B.ambientVector p u) (B.ambientVector p v) = pairing B.metric p u v :=
      (A.metric_standard _ _ _).symm.trans (B.induced p u v)
    let x := (q a).1
    let y := (r d).1
    have hratio : |inner ℝ x.val y.val / R ^ 2| ≤ 1 := by
      rw [abs_div, abs_of_nonneg (sq_nonneg R), div_le_one (sq_pos_of_ne_zero hR0)]
      simpa [hnorm, pow_two] using abs_real_inner_le_norm x.val y.val
    have hscalar : Real.cos (modelDistance B.metric x y / R) =
        inner ℝ x.val y.val / R ^ 2 := by
      rw [((hdist.2 x).1 y).1, mul_div_cancel_left₀ _ hR0]
      exact Real.cos_arccos (abs_le.mp hratio).1 (abs_le.mp hratio).2
    rw [CosineLaw, ite_eq_right hk.ne', hc, hc, hc, hs, hs,
      cos_angle (unit_initial hq) (unit_initial hr)]
    change Real.cos (modelDistance B.metric x y / R) = _
    rw [hscalar]
    change inner ℝ (q a).1.val (r d).1.val / R ^ 2 = _
    rw [hpoint hq, hpoint hr]
    simp only [greatCircle, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hpp, htan, htan', hpair, mul_zero, zero_add, add_zero]
    calc
      _ = Real.cos (a / R) * Real.cos (d / R) +
          Real.sin (a / R) * Real.sin (d / R) * pairing B.metric p u v := by
        field_simp
      _ = Real.cos (a / R) * Real.cos (d / R) +
          (k * R ^ 2) * (Real.sin (a / R) * Real.sin (d / R) * pairing B.metric p u v) := by
        rw [hcoef, one_mul]
      _ = _ := by ring

theorem hyperbolic_conditional (radius : Specs.Geo0701.ModelRadius.hyperbolicType) :
    hyperbolicType := by
  intro n hn k hk R S g C hS hg hC
  have hneg : 0 < -k := neg_pos.mpr hk
  have hR : 0 < R := inv_pos.mpr (Real.sqrt_pos.mpr hneg)
  have hR0 : R ≠ 0 := ne_of_gt hR
  have hcoef : k * R ^ 2 = -1 := by
    have h : (-k) * R ^ 2 = 1 := by
      dsimp [R]
      rw [inv_pow, Real.sq_sqrt hneg.le, mul_inv_cancel₀ hneg.ne']
    linarith only [show k * R ^ 2 = -((-k) * R ^ 2) by ring, h]
  have hc (t : ℝ) : deriv (Specs.Geo0701.ModelFunctions.sValue k) t =
      Real.cosh (t / R) := by
    rw [derivative_s, P202.ConstantCurvaturePolarData.c, ite_eq_right (not_lt.mpr hk.le),
      ite_eq_right hk.ne]
    simp [R, mul_comm]
  have hs (t : ℝ) : Specs.Geo0701.ModelFunctions.sValue k t = R * Real.sinh (t / R) := by
    change P202.ConstantCurvaturePolarData.s k t = _
    rw [P202.ConstantCurvaturePolarData.s, ite_eq_right (not_lt.mpr hk.le), ite_eq_right hk.ne]
    simp [R, div_eq_mul_inv, mul_comm]
  obtain ⟨hnormal, hdist, _⟩ := radius n hn R hR S g C hS hg hC
  obtain ⟨F, hF⟩ := ExponentialNormalCoordinates.family_exists S C
  have hpoint {p : Hyperboloid n R} {v : TangentSpace S p} {q : ℝ → Phase S}
      (hq : IsUnitRay g C p v q) (t : ℝ) :
      (q t).1.val = unitCurve R p.val (ambientDifferential S p v) t := by
    rw [← ray_endpoint hF hq t]
    exact (ModelPolarDomains.hyperbolic_unit_formula hR S g C hS hg hC F hF p v
      (unit_initial hq) t).2
  obtain ⟨c, hcChart, hsource, _, hprojection⟩ := hS
  have hacc := HyperboloidModel.hyperboloid_coordinateAcceleration hR S c hcChart hsource
    hprojection g hg C hC
  intro p
  refine ⟨rays_exist hn g C p ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨q, hq0, hqgeo, _, hformula⟩ := HyperboloidModel.unit_global_geodesic hR S c
      hcChart hsource hprojection g hg C hacc p v (unit_pairing hv)
    exact ⟨q, hq0, hqgeo, fun t => by rw [tangentNorm, (hformula t).2.2, Real.sqrt_one]⟩
  · intro u q hq a ha
    obtain ⟨_, _, _, _, _, _, _, hradial, _, _⟩ := hnormal F hF p
    rw [← ray_endpoint hF hq a, (hradial (a • u)).2.2,
      SmoothMetrics.tangentNorm_smul, unit_initial hq, mul_one, abs_of_pos ha.1]
  · intro u v q r hq hr a _ d _
    have htangent := HyperboloidModel.tangent_identification n R hR S c hcChart hsource
      hprojection p
    have htan (w : TangentSpace S p) : lorentz p.val (ambientDifferential S p w) = 0 := by
      have hm : ambientDifferential S p w ∈ tangentPlane p.val := by
        rw [← htangent.2]
        exact ⟨w, rfl⟩
      exact hm
    have htan' : lorentz (ambientDifferential S p u) p.val = 0 :=
      (HyperboloidModel.lorentz_comm _ _).trans (htan u)
    have hpp : lorentz p.val p.val = -(R ^ 2) := p.property.1
    rw [CosineLaw, ite_eq_right hk.ne, hc, hc, hc, hs, hs,
      cos_angle (unit_initial hq) (unit_initial hr)]
    rw [hdist (q a).1 (r d).1, hpoint hq, hpoint hr]
    simp only [unitCurve, HyperboloidModel.lorentz_add_left, HyperboloidModel.lorentz_add_right,
      HyperboloidModel.lorentz_smul_left, HyperboloidModel.lorentz_smul_right, hpp, htan,
      htan', ← hg p u v, mul_zero, zero_add, add_zero]
    calc
      _ = Real.cosh (a / R) * Real.cosh (d / R) -
          Real.sinh (a / R) * Real.sinh (d / R) * pairing g p u v := by
        field_simp
        ring
      _ = Real.cosh (a / R) * Real.cosh (d / R) +
          (k * R ^ 2) * (Real.sinh (a / R) * Real.sinh (d / R) * pairing g p u v) := by
        rw [hcoef]
        ring
      _ = _ := by ring

end Geo0701.ModelHinge

theorem _root_.«Geo0701».«ModelHinge».«euclidean» : _root_.«Specs».«Geo0701».«ModelHinge».«euclideanType» :=
  @_root_.«Geo0701».«ModelHinge».«euclidean_conditional»
theorem _root_.«Geo0701».«ModelHinge».«hyperbolic» : _root_.«Specs».«Geo0701».«ModelHinge».«hyperbolicType» :=
  @_root_.«Geo0701».«ModelHinge».«hyperbolic_conditional» (@_root_.«Geo0701».«ModelRadius».«hyperbolic»)
theorem _root_.«Geo0701».«ModelHinge».«spherical» : _root_.«Specs».«Geo0701».«ModelHinge».«sphericalType» :=
  @_root_.«Geo0701».«ModelHinge».«spherical_conditional» (@_root_.«Geo0701».«ModelRadius».«spherical»)

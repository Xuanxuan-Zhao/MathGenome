import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ModelRadius
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0204
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.PolarVolumeIntegration

set_option autoImplicit false

noncomputable section

open scoped ENNReal

namespace Geo0701.ModelRadius

open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.MaximalFlowData
open P202.SpaceFormData P202.ModelPolarData P202.GeodesicData P202.ExponentialData
  P202.MetricData P202.CurvatureData
open P202.Geometry.ExponentialNormalCoordinates (family_exists)
open P202.Geometry.ModelPolarDomains (model_polar_domains spherical_minimizer_norm_bound
  hyperbolic_radial_inner)
open P202.Geometry.PolarVolumeIntegration (positive_curvature_radius negative_curvature_radius
  hyperbolic_constant_sectional)
open P202.HyperboloidData (Hyperboloid lorentz)

theorem euclidean : Specs.Geo0701.ModelRadius.euclideanType := by
  intro n hn G hG
  obtain ⟨_, _, _, _, _, hflat, _, _, _⟩ := model_polar_domains
  exact (hflat n hn G hG).1

private theorem round_distances {n : ℕ} {a : ℝ} (ha : 0 < a)
    {A : EuclideanModel (n + 1)} {B : SphericalModel n a A} (hB : B.Conclusion)
    (hgeom : SphericalNormalGeometry B) : Specs.Geo0701.ModelRadius.SphericalDistances B := by
  obtain ⟨F, hF⟩ := family_exists B.manifold B.connection
  have hnorm (p : Sphere n a) : ‖p.val‖ = a := by
    simpa only [Metric.mem_sphere, dist_zero_right] using p.property
  let antipode (p : Sphere n a) : Sphere n a :=
    ⟨-p.val, by rw [Metric.mem_sphere, dist_zero_right, norm_neg, hnorm p]⟩
  have hformula (p q : Sphere n a) :
      modelDistance B.metric p q = a * Real.arccos (inner ℝ p.val q.val / a ^ 2) := by
    obtain ⟨_, _, _, _, _, _, _, _, hcos, _, _, _⟩ := hgeom F hF p
    exact hcos q
  have hbound (p q : Sphere n a) : modelDistance B.metric p q ≤ Real.pi * a := by
    rw [hformula, mul_comm Real.pi]
    exact mul_le_mul_of_nonneg_left (Real.arccos_le_pi _) ha.le
  have hdiameter (p q : Sphere n a) :
      modelDistance B.metric p q = Real.pi * a ↔ q.val = -p.val := by
    constructor
    · intro hd
      rw [hformula, mul_comm Real.pi] at hd
      have hcos := Real.arccos_eq_pi.mp (mul_left_cancel₀ ha.ne' hd)
      have hi : inner ℝ p.val q.val ≤ -(a ^ 2) := by
        have := (div_le_iff₀ (sq_pos_of_pos ha)).mp hcos
        simpa only [neg_one_mul] using this
      have hsq := norm_add_sq_real p.val q.val
      rw [hnorm p, hnorm q] at hsq
      have hz : ‖p.val + q.val‖ = 0 := by
        nlinarith [norm_nonneg (p.val + q.val)]
      exact eq_neg_of_add_eq_zero_right (norm_eq_zero.mp hz)
    · intro hq
      obtain ⟨_, _, _, _, _, _, _, _, _, hanti, _, _⟩ := hgeom F hF p
      exact hanti q hq
  let : ConnectedSpace (Sphere n a) := hB.1
  let p : Sphere n a := Classical.choice inferInstance
  have hpdist : modelDistance B.metric p (antipode p) = Real.pi * a :=
    (hdiameter p (antipode p)).2 rfl
  have hmem : Real.pi * a ∈
      Set.range (fun pq : Sphere n a × Sphere n a => modelDistance B.metric pq.1 pq.2) :=
    ⟨(p, antipode p), hpdist⟩
  have hub : Real.pi * a ∈ upperBounds
      (Set.range (fun pq : Sphere n a × Sphere n a => modelDistance B.metric pq.1 pq.2)) := by
    rintro _ ⟨⟨x, y⟩, rfl⟩
    exact hbound x y
  refine ⟨le_antisymm (csSup_le ⟨_, hmem⟩ hub) (le_csSup ⟨_, hub⟩ hmem), ?_⟩
  intro x
  refine ⟨fun q => ⟨hformula x q, hbound x q, hdiameter x q⟩, antipode x, rfl, ?_⟩
  intro q
  rw [hformula x q, hformula (antipode x) q]
  change a * Real.arccos (inner ℝ x.val q.val / a ^ 2) +
    a * Real.arccos (inner ℝ (-x.val) q.val / a ^ 2) = Real.pi * a
  rw [inner_neg_left, neg_div, Real.arccos_neg]
  ring

theorem spherical : Specs.Geo0701.ModelRadius.sphericalType := by
  intro n hn a ha A B hB
  obtain ⟨_, _, _, _, _, _, hround, _, _⟩ := model_polar_domains
  have hgeom := (hround n hn a ha A B hB).1
  have hdist := round_distances ha hB hgeom
  refine ⟨⟨hgeom, ?_⟩, hdist⟩
  intro F hF p
  obtain ⟨E, c, hE, hchart, hsource, _, hradial, _, _, _, _, _⟩ := hgeom F hF p
  refine ⟨⟨E, c, hE, hchart, ?_⟩, fun v => ⟨?_, hradial v⟩⟩
  · rw [hsource]
    ext q
    change (q.val ≠ -p.val) ↔ modelDistance B.metric p q < Real.pi * a
    have ⟨_, hle, heq⟩ := (hdist.2 p).1 q
    exact ⟨fun h => lt_of_le_of_ne hle (mt heq.mp h), fun h => mt heq.mpr (ne_of_lt h)⟩
  · intro heq
    exact spherical_minimizer_norm_bound ha B hB F hF p v heq.symm

theorem hyperbolic : Specs.Geo0701.ModelRadius.hyperbolicType := by
  intro n hn a ha S g C hproj hg hC
  obtain ⟨_, _, _, _, _, _, _, hhyper, _⟩ := model_polar_domains
  have hgeom := (hhyper n hn a ha S g C hproj hg hC).1
  obtain ⟨R, hR, _⟩ := P202.Geometry.CurvatureAlgebra.tensor_exists_unique C
  refine ⟨hgeom, ?_, R, hR, hyperbolic_constant_sectional ha S g C hproj hg hC R hR⟩
  intro p q
  obtain ⟨F, hF⟩ := family_exists S C
  obtain ⟨E, c, _, _, hsource, _, _, hv, _, _⟩ := hgeom F hF p
  let v := E.symm (c q).val
  obtain ⟨_, hexp, hdist⟩ := hv v
  have heq : fiberExponential F p v = q := by
    refine hexp.trans ?_
    have hx : (⟨E v, by simp [modelSet]⟩ : ModelSpace n .euclidean) = c q :=
      Subtype.ext (E.apply_symm_apply (c q).val)
    rw [hx]
    exact c.left_inv (by rw [hsource]; trivial)
  have hinner := hyperbolic_radial_inner ha S g C hproj hg hC F hF p v
  rw [heq] at hinner hdist
  rw [hinner, hdist]
  field_simp [ha.ne']

theorem models : Specs.Geo0701.ModelRadius.modelsType := by
  intro n hn
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨m, rfl, G, _, _, hG, _⟩ := C0204.three_models n hn 1 zero_lt_one
    refine ⟨?_, G, hG, euclidean _ hn G hG⟩
    simp [Specs.Geo0701.ModelFunctions.bValue, P202.PolarIntegrationData.rho]
  · intro k hk
    let a := (Real.sqrt k)⁻¹
    change Specs.Geo0701.ModelFunctions.bValue k = ENNReal.ofReal (Real.pi * a) ∧ _
    obtain ⟨ha, hcurv, hr⟩ := positive_curvature_radius k hk
    obtain ⟨m, rfl, _, A, B, _, hB, _⟩ := C0204.three_models n hn a ha
    obtain ⟨hgeom, hdist⟩ := spherical _ hn a ha A B hB
    obtain ⟨R, hR, hK⟩ := hB.2.2.2.1
    refine ⟨?_, A, B, hB, hgeom, hdist, R, hR, ?_⟩
    · simp only [Specs.Geo0701.ModelFunctions.bValue, P202.PolarIntegrationData.rho, ite_eq_left hk]
      exact congrArg ENNReal.ofReal hr.symm
    · intro p x y hxy
      exact (hK p x y hxy).trans hcurv
  · intro k hk
    let a := (Real.sqrt (-k))⁻¹
    change Specs.Geo0701.ModelFunctions.bValue k = ⊤ ∧ _
    obtain ⟨ha, hcurv⟩ := negative_curvature_radius k hk
    obtain ⟨m, rfl, _, _, _, _, _, _, S, ⟨c, hc, hs, ht, hpr, _⟩, g, hg, _,
      hconnected, hsimply, hcomplete, C, hC, hgeodesic, _⟩ := C0204.three_models n hn a ha
    have hproj : HasProjectionChart S := ⟨c, hc, hs, ht, hpr⟩
    obtain ⟨hgeom, hdist, R, hR, hK⟩ := hyperbolic _ hn a ha S g C hproj hg hC
    refine ⟨?_, S, g, C, hproj, hg, hC, hconnected, hsimply, hcomplete, hgeodesic,
      hgeom, hdist, R, hR, ?_⟩
    · simp [Specs.Geo0701.ModelFunctions.bValue, P202.PolarIntegrationData.rho, hk.not_gt]
    · intro p x y hxy
      exact (hK p x y hxy).trans hcurv

end Geo0701.ModelRadius

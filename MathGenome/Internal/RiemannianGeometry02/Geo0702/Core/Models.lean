import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Models
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0204
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.KillingHopf

set_option autoImplicit false
noncomputable section

namespace Geo0702.Models

open Specs.Geo0702.Core.Models
open SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.TangentData
open P202.SpaceFormData P202.MetricData P202.ConnectionData P202.CurvatureData
  P202.LeviCivitaData P202.CompletenessData P202.ConstantCurvaturePolarData
  P202.ModelPolarData P202.KillingHopfData P202.Geometry.KillingHopf

universe u v

def radius : RadiusType := radiusValue
def sphericalDifferential : SphericalDifferentialType := sphericalDifferentialValue
def hyperboloidDifferential : HyperboloidDifferentialType := hyperboloidDifferentialValue
abbrev HyperboloidModel : HyperboloidModelType := hyperboloidModelValue
abbrev SpaceForm : SpaceFormType.{u} := spaceFormValue
def scaleMetric : ScaleMetricType.{u} := scaleMetricValue

private theorem radius_pos {c : ℝ} (hc : c ≠ 0) : 0 < radius c :=
  one_div_pos.mpr (Real.sqrt_pos.mpr (abs_pos.mpr hc))

private theorem radius_sq (c : ℝ) : radius c ^ 2 = (|c|)⁻¹ := by
  simp only [radius, radiusValue, one_div, inv_pow, Real.sq_sqrt (abs_nonneg c)]

theorem sphericalQuadric : SphericalQuadric := by
  intro n c hc y
  change y ∈ Metric.sphere (0 : E (n + 1)) (radius c) ↔ _
  have hr : radius c ^ 2 = 1 / c := by
    rw [radius_sq, abs_of_pos hc, one_div]
  rw [Metric.mem_sphere, dist_zero_right, real_inner_self_eq_norm_sq, ← hr,
    sq_eq_sq₀ (norm_nonneg _) (radius_pos (ne_of_gt hc)).le]

theorem futureQuadric : FutureQuadric := by
  intro n c hc y
  change (_ = -(radius c ^ 2) ∧ 0 < y.2) ↔ _
  rw [radius_sq, abs_of_neg hc, inv_neg, neg_neg, one_div]

theorem sphericalDifferential_spec : SphericalDifferentialSpec := by
  intro n a A B p
  refine ⟨(A.coordinates p.val).injective.comp (B.inclusion.injective p),
    Set.ext (B.tangent_range p), ?_⟩
  intro v w
  exact (B.induced p v w).symm.trans
    (A.metric_standard p.val (B.inclusion.differential p v) (B.inclusion.differential p w))

theorem euclideanSpherical_exists : EuclideanSphericalExists := by
  intro n a ha
  open P202.Geometry.EuclideanSphericalModels in
    exact ⟨⟨euclideanModel n⟩, euclideanModel (n + 1), ⟨sphericalModel n a ha⟩⟩

theorem hyperboloid_exists : HyperboloidExists := by
  intro n a ha
  open P202.Geometry.HyperboloidModel in
    obtain ⟨S, ⟨c, hc, hs, ht, hproj, _⟩, g, hg, htan⟩ := induced_metric n a ha
    exact ⟨⟨S, ⟨c, hc, hs, ht, hproj⟩, inclusion_smoothAt ha S c hc hs hproj, g, htan, hg⟩⟩

theorem crossIsometry_differential : CrossIsometryDifferential.{u,v} := by
  intro n M N tM tN S T g h e p
  open P202.Geometry.KillingHopf.Transport in
    let L := tangentEquiv S T e.homeomorph e.smooth e.smooth_inverse p
    have hL : L.toLinearMap = e.linear p :=
      crossDifferential_unique S T e.homeomorph e.smooth p _ _
        (tangentPush_spec S T e.homeomorph e.smooth p) (e.differential p)
    refine ⟨L, hL, ?_⟩
    intro x y
    change pairing h (e.homeomorph p) (L.toLinearMap x) (L.toLinearMap y) = pairing g p x y
    rw [hL]
    exact e.preserves p x y

private theorem literalSpaceForm_exists (n : ℕ) (hn : 2 ≤ n) (c : ℝ) :
    Nonempty (SpaceForm.{0} n c) := by
  have modelData (a : ℝ) (ha : 0 < a) := Geo0701.C0204.three_models n hn a ha
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · obtain ⟨m, rfl, _, _, _, _, _, _, S, ⟨chart, hchart, hs, ht, hproj, _⟩,
      g, hg, _, _, hsc, hcomplete, C, hC, _, ⟨R, hR, hconst⟩, _⟩ :=
      modelData (radius c) (radius_pos (ne_of_lt hc))
    have hcurv : -(radius c ^ 2)⁻¹ = c := by simp [radius_sq, abs_of_neg hc]
    have hrad : radius c = 1 / Real.sqrt (-c) := by simp [radius, radiusValue, abs_of_neg hc]
    refine ⟨⟨_, inferInstance, S, g, C, R, hsc, hC, hR,
      fun p v w h => (hconst p v w h).trans hcurv, hcomplete,
      Or.inr (Or.inr ⟨hc, ?_⟩)⟩⟩
    rw [← hrad]
    exact ⟨S, g, ⟨chart, hchart, hs, ht, hproj⟩, hg, ⟨crossIsometry_refl S g⟩⟩
  · obtain ⟨m, rfl, G, _, _, hG, _⟩ := modelData 1 zero_lt_one
    obtain ⟨R, hR, hconst⟩ := hG.2.2.2.1
    exact ⟨⟨_, inferInstance, G.manifold, G.metric, G.connection, R,
      hG.2.1, G.leviCivita, hR, hconst, hG.2.2.1,
      Or.inl ⟨rfl, G, ⟨crossIsometry_refl G.manifold G.metric⟩⟩⟩⟩
  · obtain ⟨m, rfl, _, A, B, _, hB, _⟩ :=
      modelData (radius c) (radius_pos (ne_of_gt hc))
    obtain ⟨R, hR, hconst⟩ := hB.2.2.2.1
    have hcurv : (radius c ^ 2)⁻¹ = c := by simp [radius_sq, abs_of_pos hc]
    have hrad : radius c = 1 / Real.sqrt c := by simp [radius, radiusValue, abs_of_pos hc]
    refine ⟨⟨_, inferInstance, B.manifold, B.metric, B.connection, R, hB.2.1,
      B.leviCivita, hR, fun p v w h => (hconst p v w h).trans hcurv, hB.2.2.1,
      Or.inr (Or.inl ⟨hc, A, ?_⟩)⟩⟩
    rw [← hrad]
    exact ⟨B, ⟨crossIsometry_refl B.manifold B.metric⟩⟩

open private transportManifold from
  MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.QuotientBundles

theorem spaceForm_exists : SpaceFormExists.{u} := by
  intro n hn c
  obtain ⟨Q⟩ := literalSpaceForm_exists n hn c
  let := Q.topology
  let := Q.simply_connected
  let e : ULift.{u} Q.carrier ≃ₜ Q.carrier := Homeomorph.ulift
  let S := transportManifold Q.manifold e.symm
  have hmaps := SmoothManifolds.transportAtlas_maps (⊤ : ℕ∞)
    Q.manifold.smoothStructure.val e.symm Q.manifold.smoothStructure.property.1
  have he : IsSmoothMap S Q.manifold e := by
    simpa only [S, transportManifold, IsSmoothMap, Homeomorph.symm_symm] using hmaps.2
  have hi : IsSmoothMap Q.manifold S e.symm := hmaps.1
  let : SimplyConnectedSpace (ULift.{u} Q.carrier) := e.toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨g, C, R, hC, hR, hcurv, hcomplete, ⟨F⟩⟩ :=
    complete_curvature_geometry_of_diffeomorph S Q.manifold Q.metric Q.connection Q.leviCivita
      Q.curvature Q.represents c Q.constant_sectional Q.complete e he hi
  exact ⟨⟨_, inferInstance, S, g, C, R, inferInstance, hC, hR, hcurv, hcomplete,
    isStandardModel_of_crossIsometry F Q.standard⟩⟩

end Geo0702.Models

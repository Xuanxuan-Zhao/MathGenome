import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0204
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.HyperbolicHalfSpace
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.SectionalRecovery

set_option autoImplicit false

namespace Geo0701.C0204

open P202.SpaceFormData P202.HyperboloidData P202.MetricData P202.CurvatureData
  P202.GeodesicData
open P202.Geometry.CurvatureAlgebra (fieldLift fieldLift_value)

/-- The complete simply connected models, with their all-time unit geodesics
and the intrinsic half-space isometry to the hyperboloid. -/
theorem three_models : Specs.Geo0701.C0204.threeModelsType := by
  intro n hn a ha
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, m + 1 = n := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  obtain ⟨euclideanSpherical, hyperboloid, topology, _, halfSpace⟩ :=
    P202.Geometry.HyperbolicHalfSpace.models
  obtain ⟨G, A, B, hG, _, hB⟩ := euclideanSpherical (m + 1) hn a ha
  obtain ⟨S, ⟨c, hc, hsource, htarget, hproj, hgraph⟩, g, hg, htangent,
    C, hC, _, hsectional, hgeodesics, hgeoComplete, hcomplete⟩ :=
    hyperboloid (m + 1) hn a ha
  obtain ⟨hconnected, hsimplyConnected⟩ := topology (m + 1) a ha
  refine ⟨m, rfl, G, A, B, hG, hB, ?_,
    S, ⟨c, hc, hsource, htarget, hproj, hgraph⟩, g, hg, htangent,
    hconnected, hsimplyConnected, hcomplete, C, hC, hgeoComplete, ?_, ?_, ?_⟩
  · intro p u hu
    obtain ⟨q, hq, hformula⟩ := hG.2.2.2.2 p u
    have hunit : ‖G.coordinates p u‖ = 1 :=
      (P202.Geometry.EuclideanSphericalModels.euclidean_model_norm G p u).symm.trans hu
    exact ⟨q, hq, fun t => ⟨(hformula t).1, (hformula t).2.2.trans hunit⟩⟩
  · obtain ⟨T, hT, _⟩ := P202.Geometry.CurvatureAlgebra.tensor_exists_unique C
    refine ⟨T, hT, ?_⟩
    intro p X Y hXY
    have hgram := ne_of_gt (P202.Geometry.SectionalRecovery.gram_pos
      (pairing g p) (g.symmetric p) (g.positive p) X Y hXY)
    let U := fieldLift (S := S) p X
    let V := fieldLift (S := S) p Y
    have hU : U.val p = X := fieldLift_value p X
    have hV : V.val p = Y := fieldLift_value p Y
    have hvalue := hT U V V p
    change T.val p (U.val p) (V.val p) (V.val p) = (curvatureField C U V V).val p at hvalue
    rw [hU, hV] at hvalue
    have hcurvature := hsectional U V p
    rw [hU, hV] at hcurvature
    rw [sectionalCurvature, curvatureForm, hvalue]
    exact hcurvature hgram
  · intro p u hu
    have hunit : pairing g p u u = 1 := by
      rw [← P202.Geometry.SmoothMetrics.tangentNorm_sq g p u, hu, one_pow]
    obtain ⟨q, hq, hgeo, hunique, hformula⟩ := hgeodesics p u hunit
    refine ⟨q, hq, hgeo, hunique, fun t => ⟨(hformula t).1, (hformula t).2.1, ?_⟩⟩
    rw [tangentNorm, (hformula t).2.2, Real.sqrt_one]
  · exact halfSpace m hm a ha S g ⟨c, hc, hsource, htarget, hproj⟩ hg

end Geo0701.C0204

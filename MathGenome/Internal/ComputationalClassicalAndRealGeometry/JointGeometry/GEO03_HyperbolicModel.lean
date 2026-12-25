import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_HyperbolicModel
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.HyperboloidModel
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.CurvatureAlgebra
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.EuclideanSphericalModels

/-! The intrinsic hyperboloid specialized to curvature −1. -/
set_option autoImplicit false

namespace JointGeometry.HyperbolicModel

open P202.ConnectionData P202.GeodesicData P202.MetricData P202.CurvatureData
open P202.HyperboloidData (ambientDifferential unitCurve unitVelocity)
open P202.Geometry

set_option maxHeartbeats 1000000 in
theorem model_exists : HyperbolicModelSpecs.model_existsType := by
  intro n hn
  obtain ⟨S, hchart, g, hg, htangent, C, hC, hfield, _, hgeodesic,
    hgeodesicallyComplete, hmetricComplete⟩ :=
    P202.Geometry.HyperboloidModel.intrinsic_model n hn 1 zero_lt_one
  obtain ⟨R, hR, _⟩ := CurvatureAlgebra.tensor_exists_unique C
  have hcurvature : ∀ p v w z, R.val p v w z =
      (-1 : ℝ) • (pairing g p w z • v - pairing g p v z • w) := by
    intro p v w z
    let X := CurvatureAlgebra.fieldLift (S := S) p v
    let Y := CurvatureAlgebra.fieldLift (S := S) p w
    let Z := CurvatureAlgebra.fieldLift (S := S) p z
    simpa only [X, Y, Z, CurvatureAlgebra.fieldLift_value, one_pow, inv_one] using
      (hR X Y Z p).trans (hfield X Y Z p)
  refine ⟨S, hchart, g, C, hg, hC, htangent, ?_,
    ⟨R, hR, EuclideanSphericalModels.sectionalCurvature_of_round_formula g R (-1) hcurvature,
      hcurvature⟩, hgeodesicallyComplete, hmetricComplete, ?_, ?_⟩
  · intro p v hv hvne
    exact P202.Geometry.HyperboloidModel.tangent_positive zero_lt_one p.val p.property v hv hvne
  · intro p e he hunit
    have hrange : e ∈ Set.range (ambientDifferential S p) := by
      rw [(htangent p).2]
      exact he
    obtain ⟨u, hu⟩ := hrange
    have hspeed : pairing g p u u = 1 := by
      rw [hg p u u, hu]
      exact hunit
    obtain ⟨q, hq0, hqgeo, _, hq⟩ := hgeodesic p u hspeed
    refine ⟨q, ⟨hC, hqgeo, fun t _ => (hq t).2.2⟩, ?_, ?_, ?_⟩
    · rw [hq0]
    · rw [hq0]
      exact hu
    · intro t
      simpa only [unitCurve, unitVelocity, div_one, one_mul, hu] using
        And.intro (hq t).1 (hq t).2.1
  · intro q hq
    dsimp only
    have ht : ambientDifferential S (q 0).1 (q 0).2 ∈
        P202.HyperboloidData.tangentPlane (q 0).1.val := by
      rw [← (htangent (q 0).1).2]
      exact ⟨(q 0).2, rfl⟩
    have hspeed := hq.2.2 0 (Set.mem_univ 0)
    have hunit := (hg (q 0).1 (q 0).2 (q 0).2).symm.trans hspeed
    obtain ⟨r, _, _, hunique, hr⟩ := hgeodesic (q 0).1 (q 0).2 hspeed
    have heq : q = r := hunique q rfl hq.2.1
    subst r
    refine ⟨ht, hunit, fun t => ?_⟩
    simpa only [unitCurve, unitVelocity, div_one, one_mul] using
      And.intro (hr t).1 (hr t).2.1

end JointGeometry.HyperbolicModel

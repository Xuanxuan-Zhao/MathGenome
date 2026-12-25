import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_RoundModel
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_SpaceForms
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.ModelPolarDomains

/-! The induced round metric, its intrinsic distance, and its complete geodesics. -/

set_option autoImplicit false

noncomputable section

namespace JointGeometry.RoundModel

open P202.SpaceFormData P202.MetricData P202.GeodesicData P202.CurvatureData
open P202.Geometry.EuclideanSphericalModels
open JointGeometry.SpaceForms
open JointGeometry.RoundModelSpecs
open Set

theorem exists_round (n : ℕ) (hn : 2 ≤ n) :
    ∃ (A : EuclideanModel (n + 1)) (B : SphericalModel n 1 A), IsRound B := by
  obtain ⟨_, A, B, _, _, hB⟩ := models n hn 1 zero_lt_one
  have unitCurves := hB.2.2.2.2.2
  refine ⟨A, B, ?_⟩
  constructor
  · obtain ⟨T, hT, hK⟩ := hB.2.2.2.1
    refine ⟨T, hT, fun p X Y h => ?_⟩
    change sectionalCurvature B.metric T p X Y h = 1
    simpa only [one_pow, inv_one] using hK p X Y h
  · intro p e
    constructor
    · rintro ⟨v, hv, _⟩
      exact (B.tangent_range p e).mp ⟨v, hv⟩
    · intro he
      obtain ⟨v, hv⟩ := (B.tangent_range p e).mpr he
      exact ⟨v, hv, fun w hw => ambientLinear_injective B p (hw.trans hv.symm)⟩
  · obtain ⟨F, hF⟩ := P202.Geometry.ExponentialNormalCoordinates.family_exists
      B.manifold B.connection
    intro p q
    change P202.ModelPolarData.modelDistance B.metric p q = Real.arccos (inner ℝ p.val q.val)
    simpa only [one_pow, div_one, one_mul] using
      (P202.Geometry.ModelPolarDomains.spherical_distance_arccos zero_lt_one B hB F hF p q)
  · intro γ hγ
    dsimp only
    have hs : tangentNorm B.metric (γ 0).1 (γ 0).2 = 1 := by
      change Real.sqrt (pairing B.metric (γ 0).1 (γ 0).2 (γ 0).2) = 1
      have hspeed : pairing B.metric (γ 0).1 (γ 0).2 (γ 0).2 = 1 :=
        hγ.2.2 0 (mem_univ 0)
      rw [hspeed, Real.sqrt_one]
    refine ⟨spherical_model_tangent B _ _, (spherical_model_norm B _ _).symm.trans hs, ?_⟩
    obtain ⟨q, hq, hformula⟩ := unitCurves (γ 0).1 (γ 0).2 hs
    have heq := (hq.2.2.2 D13Unified.OpenTimeInterval.whole γ
      (mem_univ 0) rfl hγ.2.1).2
    intro t
    have ht := congrArg (fun w : Phase B.manifold => w.1.val) (heq (mem_univ t))
    rw [← ht]
    simpa only [greatCircle, div_one, one_mul] using (hformula t).1
  · intro p e he hnorm
    obtain ⟨v, hv⟩ := (B.tangent_range p e).mpr he
    change B.ambientVector p v = e at hv
    have hs : tangentNorm B.metric p v = 1 := by
      rw [spherical_model_norm, hv, hnorm]
    obtain ⟨γ, hγ, hformula⟩ := unitCurves p v hs
    refine ⟨v, γ, hv, hγ.2.1, ⟨B.leviCivita, hγ.2.2.1, ?_⟩, ?_⟩
    · intro t _
      change pairing B.metric (γ t).1 (γ t).2 (γ t).2 = 1
      rw [← P202.Geometry.SmoothMetrics.tangentNorm_sq, (hformula t).2.2, one_pow]
    · intro t
      simpa only [greatCircle, div_one, one_mul, hv] using (hformula t).1

end JointGeometry.RoundModel

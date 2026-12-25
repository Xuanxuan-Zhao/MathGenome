import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_SpaceForms

/-! The round unit sphere underlying GEO03-C05-01. -/

set_option autoImplicit false

noncomputable section

namespace JointGeometry.RoundModelSpecs

open SmoothManifolds.TangentData
open P202.SpaceFormData (E EuclideanModel SphericalModel)
open P202.GeodesicData P202.CurvatureData
open JointGeometry.SpaceFormSpecs

/-- Intrinsic and ambient properties of the same induced unit-sphere metric.
The ambient tangent vector is obtained by differentiating the inclusion. -/
structure IsRound {n : ℕ} {A : EuclideanModel (n + 1)}
    (B : SphericalModel n 1 A) : Prop where
  curvature :
    ∃ T : CurvatureTensor B.manifold, RepresentsCurvature B.connection T ∧
      ∀ p X Y h, sectionalCurvature (sphereMetric B) T p X Y h = 1
  tangent :
    ∀ (p : Sphere n) (e : E (n + 1)),
      (∃! v : TangentSpace B.manifold p, B.ambientVector p v = e) ↔
        e ∈ sphereTangentPlane p
  distance :
    ∀ p q : Sphere n, lengthDistance (sphereMetric B) p q =
      Real.arccos (sphereDot p.val q.val)
  geodesic_formula :
    ∀ γ : ℝ → Phase B.manifold,
      IsCompleteUnitSpeedGeodesic (sphereMetric B) B.connection γ →
      let p := (γ 0).1
      let e := B.ambientVector p (γ 0).2
      e ∈ sphereTangentPlane p ∧ ‖e‖ = 1 ∧
        ∀ t : ℝ, (γ t).1.val = Real.cos t • p.val + Real.sin t • e
  geodesic_exists :
    ∀ (p : Sphere n) (e : E (n + 1)), e ∈ sphereTangentPlane p → ‖e‖ = 1 →
      ∃ (v : TangentSpace B.manifold p) (γ : ℝ → Phase B.manifold),
        B.ambientVector p v = e ∧ γ 0 = ⟨p, v⟩ ∧
        IsCompleteUnitSpeedGeodesic (sphereMetric B) B.connection γ ∧
        ∀ t : ℝ, (γ t).1.val = Real.cos t • p.val + Real.sin t • e

namespace Expected

def exists_roundType : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    ∃ (A : EuclideanModel (n + 1)) (B : SphericalModel n 1 A), IsRound B

end Expected
end JointGeometry.RoundModelSpecs

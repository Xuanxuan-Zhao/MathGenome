import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_SpaceForms

/-! The shared Chapter 5 interfaces for spherical and hyperbolic geometry. -/
set_option autoImplicit false

noncomputable section

namespace JointGeometry.SpaceForms

open SmoothManifolds.TangentData
open P202.MetricData
open P202.SpaceFormData (EuclideanModel SphericalModel)

abbrev Sphere := SpaceFormSpecs.Sphere
abbrev Hyperboloid := SpaceFormSpecs.Hyperboloid

abbrev sphereDot := @SpaceFormSpecs.sphereDot
abbrev lorentz := @SpaceFormSpecs.lorentz
abbrev sphereTangentPlane := @SpaceFormSpecs.sphereTangentPlane
abbrev hyperboloidTangentPlane := @SpaceFormSpecs.hyperboloidTangentPlane
abbrev sphereAngle := @SpaceFormSpecs.sphereAngle
abbrev hyperboloidAngle := @SpaceFormSpecs.hyperboloidAngle

abbrev sphereMetric := @SpaceFormSpecs.sphereMetric
abbrev IsInducedHyperboloidMetric := @SpaceFormSpecs.IsInducedHyperboloidMetric
abbrev lengthDistance := @SpaceFormSpecs.lengthDistance

abbrev IsUnitSpeedGeodesicOn := @SpaceFormSpecs.IsUnitSpeedGeodesicOn
abbrev IsCompleteUnitSpeedGeodesic := @SpaceFormSpecs.IsCompleteUnitSpeedGeodesic
abbrev IsGeodesicLine := @SpaceFormSpecs.IsGeodesicLine
abbrev IsUnitSpeedMinimizingSegment := @SpaceFormSpecs.IsUnitSpeedMinimizingSegment
abbrev IsMinimizingArc := @SpaceFormSpecs.IsMinimizingArc

abbrev sphereSignSetoid := SpaceFormSpecs.sphereSignSetoid
abbrev SphereSignQuotient := SpaceFormSpecs.SphereSignQuotient
abbrev sphereSignProjection := @SpaceFormSpecs.sphereSignProjection

theorem sphereSignProjection_eq_iff {n : ℕ} (p q : Sphere n) :
    sphereSignProjection p = sphereSignProjection q ↔ p = q ∨ p = -q := by
  change Quotient.mk (sphereSignSetoid n) p = Quotient.mk (sphereSignSetoid n) q ↔
    (sphereSignSetoid n).r p q
  exact ⟨Quotient.exact, Quotient.sound⟩

theorem sphereMetric_pairing {n : ℕ} {A : EuclideanModel (n + 1)} (B : SphericalModel n 1 A)
    (p : Sphere n) (v w : TangentSpace B.manifold p) :
    pairing (sphereMetric B) p v w =
      sphereDot (B.ambientVector p v) (B.ambientVector p w) :=
  (B.induced p v w).symm.trans (A.metric_standard p.val _ _)

end JointGeometry.SpaceForms

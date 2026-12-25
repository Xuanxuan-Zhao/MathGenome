import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_SphericalTriangle
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.EuclideanSphericalModels
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.RiemannianVolume

noncomputable section

open MeasureTheory
open scoped BigOperators CompactlySupported

namespace JointGeometry.SphericalExcessSpecs

open SpaceFormSpecs SphericalTriangleSpecs
open P202.Geometry.EuclideanSphericalModels (sphericalModel)

/-- On the unit sphere, the Riemannian area of the convex triangle with
linearly independent vertex vectors equals its angular excess. Its boundary
has no effect on the area. -/
def sphericalAngularExcessType : Prop :=
  letI : MeasurableSpace (Sphere 2) := borel (Sphere 2)
  ∃ μ : Measure (Sphere 2), μ.Regular ∧
    (∀ D : Set (Sphere 2), IsCompact D → μ D < ⊤) ∧
    (∀ f : C_c(Sphere 2, ℝ), (∫ p, f p ∂μ) =
      P202.VolumeData.integral (sphereMetric (sphericalModel 2 1 zero_lt_one)) f) ∧
    ∀ T : Triangle, μ (region T) < ⊤ ∧ μ (interior T) = μ (region T) ∧
      (μ (region T)).toReal = (∑ i : Fin 3, angle T i) - Real.pi

end JointGeometry.SphericalExcessSpecs

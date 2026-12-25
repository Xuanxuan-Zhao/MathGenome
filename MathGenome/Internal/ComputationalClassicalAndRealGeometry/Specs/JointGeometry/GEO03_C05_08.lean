import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_KleinTriangle

/-! GEO03-C05-08 for the upper unit hyperboloid with its induced metric. -/

set_option autoImplicit false

namespace JointGeometry.AngularDefectSpecs

open SmoothManifolds.AtlasData (SmoothManifold)
open P202.MetricData (RiemannianMetric)
open P202.ModelPolarData (HasProjectionChart)
open P202.HyperboloidData (spatialDot)
open SpaceFormSpecs (Hyperboloid IsInducedHyperboloidMetric)
open KleinTriangleSpecs (Triangle angle area)

/-- The area of any noncollinear closed-Klein-disk triangle is finite and
equals the angular defect. The shared angle assigns zero to ideal vertices. -/
def angularDefectType : Prop :=
  ∀ {S : SmoothManifold 2 .euclidean (Hyperboloid 2)}
    (g : RiemannianMetric S) (hg : IsInducedHyperboloidMetric g),
    HasProjectionChart S →
    ∀ T : Triangle,
      area g hg T < ⊤ ∧ (area g hg T).toReal = Real.pi - ∑ i : Fin 3, angle T i

/-- Three vertices on the Klein boundary give hyperbolic area π. -/
def allIdealAreaType : Prop :=
  ∀ {S : SmoothManifold 2 .euclidean (Hyperboloid 2)}
    (g : RiemannianMetric S) (hg : IsInducedHyperboloidMetric g),
    HasProjectionChart S →
    ∀ T : Triangle, (∀ i, spatialDot (T.vertex i) (T.vertex i) = 1) →
      area g hg T = ENNReal.ofReal Real.pi

end JointGeometry.AngularDefectSpecs

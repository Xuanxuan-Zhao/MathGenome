import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.InjectivityRadius

set_option autoImplicit false

namespace Geo0701.InjectivityRadius

open SmoothManifolds.AtlasData SmoothManifolds.MaximalFlowData
open P202.MetricData P202.GeodesicData
open scoped ENNReal

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M}

/-- The time-one exponential maps the whole open tangent ball of radius `r`
diffeomorphically onto its image. -/
def DiffeoBall (g : RiemannianMetric S) (F : CurveFamily (Phase S))
    (p : M) (r : ℝ) : Prop :=
  Geo0701Specs.InjectivityRadius.DiffeoBallValue g F p r

/-- The pointwise injectivity radius at `p`. -/
noncomputable def injAt (g : RiemannianMetric S) (F : CurveFamily (Phase S))
    (p : M) : ℝ≥0∞ :=
  Geo0701Specs.InjectivityRadius.injAtValue g F p

/-- The infimum of the pointwise injectivity radii of the manifold. -/
noncomputable def inj (g : RiemannianMetric S) (F : CurveFamily (Phase S)) : ℝ≥0∞ :=
  Geo0701Specs.InjectivityRadius.injValue g F

end Geo0701.InjectivityRadius

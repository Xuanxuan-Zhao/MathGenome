import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.CutPolarDomain

/-! Unit tangent data for the joint cut time in GEO-07-01, C02.10. -/

set_option autoImplicit false
open scoped ENNReal

namespace Geo0701

open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.TangentData
  SmoothManifolds.MaximalFlowData
open P202.MetricData P202.GeodesicData P202.CutTimeData

universe u
variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

/-- Unit vectors in the actual geodesic phase space. -/
def UnitTangent (g : RiemannianMetric S) : Type u :=
  {w : Phase S // tangentNorm g w.1 w.2 = 1}

/-- The subspace topology from the tangent bundle. -/
noncomputable instance unitTangentTopology (g : RiemannianMetric S) :
    TopologicalSpace (UnitTangent g) :=
  TopologicalSpace.induced (fun w : UnitTangent g => w.val) (phaseTopology S)

/-- The fixed-fiber sphere topology in linear coordinates. -/
abbrev unitDirectionTopology (g : RiemannianMetric S) (p : M)
    (E : TangentSpace S p ≃ₗ[ℝ] Euclidean n) : TopologicalSpace (UnitDirection g p) :=
  P202.CutPolarData.directionTopology g p E

/-- The original cut time evaluated at the base point and direction of a unit vector. -/
noncomputable def jointCut (g : RiemannianMetric S) (F : CurveFamily (Phase S))
    (w : UnitTangent g) : ℝ≥0∞ :=
  cutTime g F w.val.1 ⟨w.val.2, w.property⟩

/-- The bundle projection restricted to unit vectors. -/
def unitProjection (g : RiemannianMetric S) (w : UnitTangent g) : M :=
  SmoothManifolds.TangentBundleData.projection S w.val

/-- Inclusion of the unit sphere of one tangent fiber. -/
def unitFiberInclusion (g : RiemannianMetric S) (p : M)
    (v : UnitDirection g p) : UnitTangent g :=
  ⟨⟨p, v.val⟩, v.property⟩

/-- Real scalar multiplication in the fiber, viewed in the full tangent bundle. -/
def scaleUnitTangent (g : RiemannianMetric S) (t : ℝ) (w : UnitTangent g) : Phase S :=
  ⟨w.val.1, t • w.val.2⟩

end Geo0701

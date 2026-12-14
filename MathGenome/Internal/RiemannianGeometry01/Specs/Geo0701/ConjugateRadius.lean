import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.ExponentialJacobi
import Mathlib.Basic.ENNReal.Basic

set_option autoImplicit false

namespace Specs.Geo0701.ConjugateRadius

open SmoothManifolds.AtlasData SmoothManifolds.TangentData SmoothManifolds.MaximalFlowData
open P202.ConnectionData P202.MetricData P202.LeviCivitaData P202.CurvatureData
open P202.GeodesicData P202.ExponentialJacobiData
open scoped ENNReal

universe u

def conjugateTimesType :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (R : CurvatureTensor S), RepresentsCurvature C R →
    ∀ (F : CurveFamily (Phase S)), IsMaximalFamily S C F → Set ℝ≥0∞

/-- The positive conjugate times measured from the initial point of each
unit-speed geodesic. The maximal-family hypothesis supplies membership at zero. -/
noncomputable def conjugateTimesValue : conjugateTimesType.{u} :=
  fun {_} {M} [_] S g C _ R _ F hF =>
    {r | ∃ (p : M) (v : TangentSpace S p) (t : ℝ),
      tangentNorm g p v = 1 ∧ 0 < t ∧
        ∃ ht : t ∈ (F.interval ⟨p, v⟩).carrier,
          ConjugateAlong S C R (F.interval ⟨p, v⟩) (F.curve ⟨p, v⟩)
            ⟨0, (hF ⟨p, v⟩).1⟩ ⟨t, ht⟩ ∧ r = ENNReal.ofReal t}

def conjType :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (R : CurvatureTensor S), RepresentsCurvature C R →
    ∀ (F : CurveFamily (Phase S)), IsMaximalFamily S C F → ℝ≥0∞

/-- The global conjugate radius, with empty infimum equal to infinity. -/
noncomputable def conjValue : conjType.{u} :=
  fun {_} {_} [_] S g C hC R hR F hF =>
    sInf (conjugateTimesValue S g C hC R hR F hF)

end Specs.Geo0701.ConjugateRadius

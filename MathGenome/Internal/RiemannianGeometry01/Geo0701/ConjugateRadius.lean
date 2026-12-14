import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.ExponentialJacobi
import Mathlib.Basic.ENNReal.Basic

set_option autoImplicit false

namespace Geo0701

open SmoothManifolds.AtlasData SmoothManifolds.TangentData SmoothManifolds.MaximalFlowData
open P202.ConnectionData P202.MetricData P202.LeviCivitaData P202.CurvatureData
open P202.GeodesicData P202.ExponentialJacobiData
open scoped ENNReal

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]

/-- Positive conjugate times along the maximal geodesics with unit initial velocity. -/
noncomputable def conjugateTimes
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)) (_hC : IsLeviCivita g C)
    (R : CurvatureTensor S) (_hR : RepresentsCurvature C R)
    (F : CurveFamily (Phase S)) (hF : IsMaximalFamily S C F) : Set ℝ≥0∞ :=
  {r | ∃ (p : M) (v : TangentSpace S p) (t : ℝ),
    tangentNorm g p v = 1 ∧ 0 < t ∧
      ∃ ht : t ∈ (F.interval ⟨p, v⟩).carrier,
        ConjugateAlong S C R (F.interval ⟨p, v⟩) (F.curve ⟨p, v⟩)
          ⟨0, (hF ⟨p, v⟩).1⟩ ⟨t, ht⟩ ∧ r = ENNReal.ofReal t}

/-- The global conjugate radius, equal to infinity when there are no positive
conjugate times. -/
noncomputable def conj
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C)
    (R : CurvatureTensor S) (hR : RepresentsCurvature C R)
    (F : CurveFamily (Phase S)) (hF : IsMaximalFamily S C F) : ℝ≥0∞ :=
  sInf (conjugateTimes S g C hC R hR F hF)

end Geo0701

import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ConjugateRadius
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.InjectivityRadius
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0301

set_option autoImplicit false

namespace Specs.Geo0701.ConjugateBounds

open SmoothManifolds.AtlasData SmoothManifolds.TangentData SmoothManifolds.MaximalFlowData
open P202.ConnectionData P202.MetricData P202.LeviCivitaData P202.CurvatureData
open P202.GeodesicData P202.CompletenessData P202.ExponentialData P202.ExponentialJacobiData
open Geo0701Specs.InjectivityRadius
open Specs.Geo0701.ConjugateRadius

universe u

/-- For a unit-speed geodesic, any chosen time origin gives a member of
the maximal family, defined for all time and agreeing on the original interval. -/
def unitGeodesicFromTime : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M],
    0 < n →
    ∀ (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S)
      (C : Connection (tangentBundle S)), IsLeviCivita g C → LengthMetricComplete g →
    ∀ (F : CurveFamily (Phase S)), IsMaximalFamily S C F →
    ∀ (I : D13Unified.OpenTimeInterval) (q : ℝ → Phase S),
      IsGeodesicOn S C I.carrier q →
    ∀ a ∈ I.carrier, tangentNorm g (q a).1 (q a).2 = 1 →
      (F.interval (q a)).carrier = Set.univ ∧
        ∀ t ∈ I.carrier, F.curve (q a) (t - a) = q t

/-- Positive conjugate times are exactly the lengths of singular vectors in
the domain of the time-one fiber exponential. -/
def conjugateTimeIffSingular : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M],
    0 < n →
    ∀ (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S)
      (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C),
      LengthMetricComplete g →
    ∀ (R : CurvatureTensor S) (hR : RepresentsCurvature C R)
      (F : CurveFamily (Phase S)) (hF : IsMaximalFamily S C F) (t : ℝ), 0 < t →
      (ENNReal.ofReal t ∈ conjugateTimesValue S g C hC R hR F hF ↔
        ∃ (p : M) (v : TangentSpace S p), tangentNorm g p v = t ∧
          (⟨p, v⟩ : Phase S) ∈ exponentialDomain F ∧
          ¬ Function.Bijective (fiberDifferential S F p v))

/-- Every vector strictly shorter than the conjugate radius has a defined,
bijective exponential differential. -/
def nonsingularOfLtConj : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M],
    0 < n →
    ∀ (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S)
      (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C),
      LengthMetricComplete g →
    ∀ (R : CurvatureTensor S) (hR : RepresentsCurvature C R)
      (F : CurveFamily (Phase S)) (hF : IsMaximalFamily S C F)
      (p : M) (v : TangentSpace S p),
      ENNReal.ofReal (tangentNorm g p v) < conjValue S g C hC R hR F hF →
        (⟨p, v⟩ : Phase S) ∈ exponentialDomain F ∧
          Function.Bijective (fiberDifferential S F p v)

/-- The global injectivity radius is at most the conjugate radius, including
the case of an empty set of conjugate times. -/
def injLeConj : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M],
    0 < n →
    ∀ (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S)
      (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C),
      LengthMetricComplete g →
    ∀ (R : CurvatureTensor S) (hR : RepresentsCurvature C R)
      (F : CurveFamily (Phase S)) (hF : IsMaximalFamily S C F),
      injValue g F ≤ conjValue S g C hC R hR F hF

end Specs.Geo0701.ConjugateBounds

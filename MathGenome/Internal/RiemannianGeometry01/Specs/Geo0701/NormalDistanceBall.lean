import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.InjectivityRadius
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.RadialData

set_option autoImplicit false

namespace Geo0701Specs.NormalDistanceBall

open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.MaximalFlowData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.GeodesicData
  P202.ExponentialData P202.CompleteExponentialData P202.CutTimeData

universe u

/-- The exponential is defined on the open fiber ball, preserves distance
from its center there, and maps it onto the open length-distance ball. -/
def OpenBallImage {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S)
    (F : CurveFamily (Phase S)) (p : M) (r : ℝ) : Prop :=
  (∀ v : TangentSpace S p, tangentNorm g p v < r →
    (⟨p, v⟩ : Phase S) ∈ exponentialDomain F ∧
      lengthDistance g p (fiberExponential F p v) = tangentNorm g p v) ∧
  fiberExponential F p '' {v : TangentSpace S p | tangentNorm g p v < r} =
    {q : M | lengthDistance g p q < r}

/-- Each smaller radius admits an enclosing normal chart and the open-ball
identification in the original length metric. -/
def smaller_ballType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [PreconnectedSpace M]
    {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (F : CurveFamily (Phase S)), IsMaximalFamily S C F →
    ∀ (p : M) (R : ℝ), 0 < R →
    ENNReal.ofReal R ≤ Geo0701Specs.InjectivityRadius.injAtValue g F p →
    ∀ ρ : ℝ, 0 < ρ → ρ < R →
      (∃ (r : ℝ) (E : TangentSpace S p ≃ₗ[ℝ] Euclidean n)
        (c : ModelChart n .euclidean M),
        ρ < r ∧ IsOrthonormalCoordinates g p E ∧ IsNormalChart g F p E r c) ∧
      OpenBallImage g F p ρ

/-- The open ball is still identified when the radius equals the injectivity
radius. -/
def open_ballType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [PreconnectedSpace M]
    {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (F : CurveFamily (Phase S)), IsMaximalFamily S C F →
    ∀ (p : M) (R : ℝ), 0 < R →
    ENNReal.ofReal R ≤ Geo0701Specs.InjectivityRadius.injAtValue g F p →
    OpenBallImage g F p R

/-- Every positive time below the radius belongs to the actual geodesic
interval and strictly precedes the cut time. -/
def before_cutType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [PreconnectedSpace M]
    {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (F : CurveFamily (Phase S)), IsMaximalFamily S C F →
    ∀ (p : M) (R : ℝ), 0 < R →
    ENNReal.ofReal R ≤ Geo0701Specs.InjectivityRadius.injAtValue g F p →
    ∀ (v : UnitDirection g p) (t : ℝ), 0 < t → t < R →
      (t, v) ∈ Geo0701Specs.RadialData.precutDomain g F p

end Geo0701Specs.NormalDistanceBall

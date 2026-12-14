import Mathlib.Basic.ENNReal.Basic
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.ExponentialNormalCoordinates

/-! The pointwise injectivity radius of C02.10, using the exponential on its
actual time-one domain as in C05.02, and its infimum over base points. -/
set_option autoImplicit false

namespace Geo0701Specs.InjectivityRadius

open SmoothManifolds.ModelData SmoothManifolds.AtlasData
  SmoothManifolds.TangentData SmoothManifolds.MaximalFlowData
open P202.MetricData P202.GeodesicData P202.ExponentialData
open scoped ENNReal

universe u

def DiffeoBallType :=
  {n : ℕ} → {M : Type u} → [TopologicalSpace M] →
  {S : SmoothManifold n .euclidean M} →
  RiemannianMetric S → CurveFamily (Phase S) → M → ℝ → Prop

/-- The exponential is a diffeomorphism on the open metric ball in the fiber. -/
def DiffeoBallValue : DiffeoBallType :=
  fun {_} {M} [_] {S} g F p r =>
    ∃ (E : TangentSpace S p ≃ₗ[ℝ] Euclidean _) (c : ModelChart _ .euclidean M),
      IsOrthonormalCoordinates g p E ∧ IsNormalChart g F p E r c

def injAtType :=
  {n : ℕ} → {M : Type u} → [TopologicalSpace M] →
  {S : SmoothManifold n .euclidean M} →
  RiemannianMetric S → CurveFamily (Phase S) → M → ℝ≥0∞

/-- Supremum of the positive real radii on which the exponential is a diffeomorphism. -/
noncomputable def injAtValue : injAtType :=
  fun {_} {_} [_] {_} g F p =>
    sSup (ENNReal.ofReal '' {r : ℝ | 0 < r ∧ DiffeoBallValue g F p r})

def injType :=
  {n : ℕ} → {M : Type u} → [TopologicalSpace M] →
  {S : SmoothManifold n .euclidean M} →
  RiemannianMetric S → CurveFamily (Phase S) → ℝ≥0∞

/-- Infimum of the pointwise injectivity radii. -/
noncomputable def injValue : injType :=
  fun {_} {_} [_] {_} g F => ⨅ p, injAtValue g F p

end Geo0701Specs.InjectivityRadius

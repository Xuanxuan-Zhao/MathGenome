import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GMotions

open MeasureTheory Set
open scoped ENNReal
namespace A056.Geometry.GSurfacePolarSpec

def surface_eq : Prop := ∀ (n : ℕ) [NeZero n],
  σ n = ((n : ℝ≥0∞) * κ n) • σ₀ n

def surface_one : Prop := σ 1 = Measure.count

def polar_measure : Prop := ∀ (n : ℕ) [NeZero n],
  MeasurePreserving (homeomorphUnitSphereProd (E n))
    ((euclideanVolume n).comap Subtype.val)
    ((σ n).prod (Measure.volumeIoiPow (n - 1)))

def polar_integral : Prop := ∀ {n : ℕ} [NeZero n] (f : E n → ℝ),
  Integrable f (euclideanVolume n) →
  (∫ x, f x ∂euclideanVolume n) =
    ∫ u, ∫ r in Ioi (0 : ℝ), r ^ (n - 1) * f (r • u.val) ∂volume ∂σ n

end A056.Geometry.GSurfacePolarSpec

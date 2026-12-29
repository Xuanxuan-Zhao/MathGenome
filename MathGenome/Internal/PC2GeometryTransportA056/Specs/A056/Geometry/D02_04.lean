import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.D02_A02

open MeasureTheory Set Metric
namespace A056.Geometry

def santaloProductSpec : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ K : ConvexBody (E n),
    let C := (K : Set (E n))
    (interior C).Nonempty →
    let s := santaloPoint C
    let L := (fun x => x - s) '' C
    s ∈ interior C ∧
    (∀ z ∈ interior C, IsMinOn (polarVolume C) (interior C) z ↔ z = s) ∧
    (∀ z ∈ interior C, z = s ↔
      (polarVolume C z)⁻¹ • (∫ y in diamondPolar ((fun x => x - z) '' C),
        y ∂euclideanVolume n) = 0) ∧
    (∀ (T : E n ≃ₗ[ℝ] E n) (b : E n),
      santaloPoint ((fun x => T x + b) '' C) = T s + b) ∧
    volume C * volume (diamondPolar L) ≤ κ n ^ 2 ∧
    (volume C * volume (diamondPolar L) = κ n ^ 2 ↔ IsEllipsoid C)

def santaloIntervalSpec : Prop :=
  ∀ K : ConvexBody (E 1),
    let C := (K : Set (E 1))
    (interior C).Nonempty →
    let s := santaloPoint C
    let L := (fun x => x - s) '' C
    ∃ r : ℝ, 0 < r ∧ C = closedBall s r ∧ L = closedBall 0 r ∧
      diamondPolar L = closedBall 0 r⁻¹ ∧
      volume C * volume (diamondPolar L) = 4 ∧ κ 1 ^ 2 = 4

end A056.Geometry

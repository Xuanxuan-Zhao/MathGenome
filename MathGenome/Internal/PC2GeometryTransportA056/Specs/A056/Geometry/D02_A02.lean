import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GPolarMinimum
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GEllipsoids

open MeasureTheory Set
namespace A056.Geometry

/-- D02.A02, including the one-dimensional case. -/
def minimizingPolarProductSpec : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ K : ConvexBody (E n),
    let C := (K : Set (E n))
    (0 : E n) ∈ interior C → IsMinOn (polarVolume C) (interior C) 0 →
    volume C * volume (diamondPolar C) ≤ κ n ^ 2 ∧
      (volume C * volume (diamondPolar C) = κ n ^ 2 ↔ IsCenteredEllipsoid C)

end A056.Geometry

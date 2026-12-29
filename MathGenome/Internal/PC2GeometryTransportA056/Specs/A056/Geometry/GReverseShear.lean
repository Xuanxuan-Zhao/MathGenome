import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GPolarStep
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GEllipsoids

open MeasureTheory Set
open scoped Pointwise RealInnerProductSpace
namespace A056.Geometry

def ReverseShearSpec : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ K : ConvexBody (E n),
    let C := (K : Set (E n))
    (interior C).Nonempty → santaloPoint C = 0 → -C = C →
    ∀ u : E n, ‖u‖ = 1 →
    let D := diamondPolar (steiner u (diamondPolar C))
    volume C * volume (diamondPolar C) = volume D * volume (diamondPolar D) →
    IsCenteredEllipsoid D → IsCenteredEllipsoid C

end A056.Geometry

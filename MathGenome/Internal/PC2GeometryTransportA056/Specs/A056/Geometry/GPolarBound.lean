import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GPolarStep
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.D02_A01

open MeasureTheory Set
open scoped RealInnerProductSpace
namespace A056.Geometry

def polarBoundSpec : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ K : ConvexBody (E n),
    (interior (K : Set (E n))).Nonempty → santaloPoint (K : Set (E n)) = 0 →
    volume (K : Set (E n)) * volume (diamondPolar (K : Set (E n))) ≤ κ n ^ 2 ∧
    (volume (K : Set (E n)) * volume (diamondPolar (K : Set (E n))) = κ n ^ 2 →
      (∀ u : E n, ‖u‖ = 1 → bodySupport K u = bodySupport K (-u)) ∧
      ∀ x ∈ K, -x ∈ K)

end A056.Geometry

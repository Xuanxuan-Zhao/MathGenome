import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.MinimizerData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.BVJumps

open MeasureTheory Set
namespace A056

/-- The relative perimeter on the whole line is a single unit atom.
We use the right-continuous representatives for both orientations. -/
def minimizingLineBoundarySpec : Prop :=
  ∀ {s : Set (E 1)}, GloballyMinimizesPerimeter s → perimeter s univ ≠ 0 →
    ∃ p : ↥(univ : Set (E 1)),
      IsPerimeterMeasure s (Measure.dirac p) ∧
      (∀ μ : Measure (↥(univ : Set (E 1))), IsPerimeterMeasure s μ →
        μ = Measure.dirac p ∧ μ.support = {p}) ∧
      (s =ᵐ[volume] {x : E 1 | x 0 < p.val 0} ∨
       s =ᵐ[volume] {x : E 1 | p.val 0 ≤ x 0}) ∧
      (IsSetCone s → p.val = 0)

end A056

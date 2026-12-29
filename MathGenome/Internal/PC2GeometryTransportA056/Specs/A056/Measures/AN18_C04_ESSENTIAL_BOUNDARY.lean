import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.PerimeterData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.HausdorffData

open MeasureTheory
namespace A056

def essentialBoundarySpec : Prop :=
  ∀ {n : ℕ} [NeZero n] {Ω s : Set (E n)}, IsOpen Ω →
    HasLocallyFinitePerimeter Ω s → ∀ {μ : Measure Ω} {ν : Ω → E n},
    IsOutwardPolar s μ ν →
    reducedBoundary μ ν ⊆ essentialBoundary Ω s ∧
    H (n-1 : ℕ) (essentialBoundary Ω s \ reducedBoundary μ ν) = 0 ∧
    (n = 1 → reducedBoundary μ ν = essentialBoundary Ω s)

end A056

import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.AN18_C04_BLOWUP
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.RectifiableData

open MeasureTheory
open scoped RealInnerProductSpace
namespace A056

/-- All points are covered by graphs over entire orthogonal hyperplanes. -/
def reducedGraphsSpec : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ {Ω s : Set (E n)}, IsOpen Ω →
    HasLocallyFinitePerimeter Ω s → ∀ {μ : Measure Ω} {ν : Ω → E n},
    IsOutwardPolar s μ ν →
    CountablyRectifiable (n-1) (reducedBoundary μ ν) ∧
    ∃ (e : ℕ → E n) (u : ℕ → E (n-1) →ₗᵢ[ℝ] E n) (g : ℕ → E (n-1) → ℝ),
      (∀ i, ‖e i‖ = 1 ∧ (∀ z, ⟪u i z, e i⟫ = 0) ∧ LipschitzWith 1 (g i)) ∧
      reducedBoundary μ ν ⊆ ⋃ i, Set.range (fun z => u i z + g i z • e i)

end A056

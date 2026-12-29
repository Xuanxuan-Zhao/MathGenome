import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.BallFlux

open MeasureTheory Metric Set
open scoped ENNReal
namespace A056.BallFlux

def simultaneousSpec : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ {Ω s : Set (E n)}, IsOpen Ω →
    HasLocallyFinitePerimeter Ω s → ∀ {μ : Measure Ω} {ν : Ω → E n},
    IsOutwardPolar s μ ν → ∀ x ∈ Ω,
    (∀ X, IsBVTest Ω X → ∀ᵐ r : ℝ, r ∈ radii Ω x → flux s μ ν x r X) →
    ∀ᵐ r : ℝ, r ∈ radii Ω x → area s x r < ∞ →
      perimeter (s ∩ ball x r) univ ≤ μ (Subtype.val ⁻¹' ball x r) + area s x r ∧
      ∀ X, IsBVTest Ω X → flux s μ ν x r X

end A056.BallFlux

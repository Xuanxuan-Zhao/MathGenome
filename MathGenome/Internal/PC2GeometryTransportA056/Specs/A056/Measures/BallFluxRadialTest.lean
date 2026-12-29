import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.BallFlux

noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace ContDiff
namespace A056.BallFlux

def radialTestSpec : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ {Ω s : Set (E n)}, IsOpen Ω →
    HasLocallyFinitePerimeter Ω s → ∀ {μ : Measure Ω} {ν : Ω → E n},
    IsOutwardPolar s μ ν → ∀ x ∈ Ω, ∀ X, IsBVTest Ω X →
    ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi 0 →
    let F := fun t : ℝ => ∫ r in Ioi t, φ r
    (∫ y, F (dist y.val x) * ⟪X y.val, ν y⟫ ∂μ) =
      (∫ y in s, F (dist y x) * divergence X y ∂euclideanVolume n) -
      ∫ y in s, φ (dist y x) * ⟪X y, (dist y x)⁻¹ • (y - x)⟫ ∂euclideanVolume n

end A056.BallFlux

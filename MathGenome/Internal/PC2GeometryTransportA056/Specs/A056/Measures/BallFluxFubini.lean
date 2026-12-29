import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.BallFlux

open MeasureTheory Metric Set
open scoped RealInnerProductSpace ContDiff
namespace A056.BallFlux

def fubiniStatement : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ {Ω s : Set (E n)}, IsOpen Ω →
    HasLocallyFinitePerimeter Ω s → ∀ {μ : Measure Ω} {ν : Ω → E n},
    IsOutwardPolar s μ ν → ∀ x ∈ Ω, ∀ X, IsBVTest Ω X →
    (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi 0 →
      (∫ y, (∫ r in Ioi (dist y.val x), φ r) * ⟪X y.val, ν y⟫ ∂μ) =
      (∫ y in s, (∫ r in Ioi (dist y x), φ r) * divergence X y ∂euclideanVolume n) -
      ∫ y in s, φ (dist y x) * ⟪X y, (dist y x)⁻¹ • (y - x)⟫ ∂euclideanVolume n) →
    (∀ g : E n → ℝ, IntegrableOn g s (euclideanVolume n) →
      Integrable (fun t => ∫ y in s ∩ sphere x t, g y ∂H (↑(n-1) : ℝ)) volume) →
    (∀ (g : E n → ℝ) (φ : ℝ → ℝ),
      IntegrableOn (fun y => φ (dist y x) * g y) s (euclideanVolume n) →
      (∫ y in s, φ (dist y x) * g y ∂euclideanVolume n) =
        ∫ t : ℝ, φ t * ∫ y in s ∩ sphere x t, g y ∂H (↑(n-1) : ℝ)) →
    ∀ᵐ r : ℝ, r ∈ radii Ω x → flux s μ ν x r X

end A056.BallFlux

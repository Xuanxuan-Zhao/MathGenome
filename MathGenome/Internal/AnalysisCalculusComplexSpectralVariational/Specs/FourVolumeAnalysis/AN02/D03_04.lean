import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.NormalizedBall

namespace FourVolumeAnalysis.AN02.Expected
open Metric

/-- AN02-D03-04. The equations are extended arbitrarily outside the closed ball.
The parameter space is used only through its norm of differences. -/
def uniformImplicitSolution : Prop :=
  ∀ {P X Y : Type*} [NormedAddCommGroup P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (W : Set P) (H : W → X → Y) (B : X ≃L[ℝ] Y) (b : X) (r q ρ L : ℝ),
    0 ≤ q → q < 1 → 0 ≤ L →
    (∀ p : W, ∀ x ∈ closedBall b r, ∀ z ∈ closedBall b r,
      ‖B.symm (H p x - H p z) - (x - z)‖ ≤ q * ‖x - z‖) →
    (∀ p : W, ‖B.symm (H p b)‖ ≤ ρ ∧ ρ < (1 - q) * r) →
    (∀ p p' : W, ∀ x ∈ closedBall b r,
      ‖B.symm (H p x - H p' x)‖ ≤ L * ‖(p : P) - (p' : P)‖) →
    ∃ φ : W → X, ∀ p : W,
      φ p ∈ closedBall b r ∧ H p (φ p) = 0 ∧
      (∀ x ∈ closedBall b r, H p x = 0 → x = φ p) ∧
      φ p ∈ ball b r ∧
      ‖φ p - b‖ ≤ ‖B.symm (H p b)‖ / (1 - q) ∧
      (∀ p' : W, ‖φ p - φ p'‖ ≤ L / (1 - q) * ‖(p : P) - (p' : P)‖) ∧
      (∀ (K : W → X → Y) (δ : ℝ) (u : X), u ∈ closedBall b r → K p u = 0 →
        (∀ x ∈ closedBall b r, ‖B.symm (H p x - K p x)‖ ≤ δ) →
        ‖u - φ p‖ ≤ δ / (1 - q))

end FourVolumeAnalysis.AN02.Expected

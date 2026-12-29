import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch04.DiskCauchyDerivatives

open Metric D12Complex

namespace Specs.NotesR057.D12.U034

/-- R057-D12-034. All orders use the same contour and the same maximizing point. -/
def diskConclusions (a : ℂ) (r : ℝ) (f : ℂ → ℂ) : Prop :=
  (∀ n : ℕ, HolomorphicOn (ball a r) (iteratedDeriv n f) ∧
    ContinuousOn (iteratedDeriv n f) (ball a r) ∧
    ∀ z ∈ ball a r, HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n + 1) f z) z) ∧
  (∀ (z : ℂ), ‖z - a‖ < r → ∀ n : ℕ, iteratedDeriv n f z =
    (n.factorial : ℂ) / (2 * Real.pi * Complex.I) *
      (Specs.D12Complex.Ch04.DiskCauchyFormula.circlePath_value a r).integral
        (fun w => f w / (w - z) ^ (n + 1))) ∧
  (∀ M : ℝ, (∀ w ∈ sphere a r, ‖f w‖ ≤ M) → ∀ n : ℕ,
    ‖iteratedDeriv n f a‖ ≤ (n.factorial : ℝ) * M / r ^ n) ∧
  ∃ b ∈ sphere a r, (∀ w ∈ sphere a r, ‖f w‖ ≤ ‖f b‖) ∧
    ∀ n : ℕ, ‖iteratedDeriv n f a‖ ≤ (n.factorial : ℝ) * ‖f b‖ / r ^ n

def diskDerivatives_type : Prop :=
  ∀ (a : ℂ) (r : ℝ) (f : ℂ → ℂ), 0 < r →
    ContinuousOn f (closedBall a r) → HolomorphicOn (ball a r) f →
    diskConclusions a r f

def neighborhoodDerivatives_type : Prop :=
  ∀ (a : ℂ) (r : ℝ) (U : Set ℂ) (f : ℂ → ℂ), 0 < r →
    HolomorphicOn U f → closedBall a r ⊆ U → diskConclusions a r f

end Specs.NotesR057.D12.U034

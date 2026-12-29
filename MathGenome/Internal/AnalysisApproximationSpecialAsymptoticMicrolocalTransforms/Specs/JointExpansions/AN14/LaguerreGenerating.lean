import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.LaguerreRodrigues
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

open Polynomial
noncomputable section
namespace JointExpansions.AN14.Specs

def laguerre_generating : Prop :=
  ∀ (a : ℝ), -1 < a → ∀ (x : ℝ) (t : ℂ), ‖t‖ < 1 →
    HasSum (fun n : ℕ => Complex.ofReal ((laguerre a n).eval x) * t ^ n)
      ((1-t) ^ (-(a : ℂ)-1) * Complex.exp (-↑x*t/(1-t)))

def laguerre_branch : Prop :=
  ∀ (a : ℝ), -1 < a → ∀ x : ℝ,
    let G := fun t : ℂ => (1-t) ^ (-(a : ℂ)-1) * Complex.exp (-↑x*t/(1-t))
    AnalyticOnNhd ℂ G (Metric.ball 0 1) ∧ G 0 = 1

def laguerre_recurrence : Prop :=
  ∀ (a : ℝ) (n : ℕ), 1 ≤ n →
    C ((n : ℝ)+1) * laguerre a (n+1) =
      (C (2*(n : ℝ)+a+1) - X) * laguerre a n - C ((n : ℝ)+a) * laguerre a (n-1)

def laguerre_derivative : Prop :=
  ∀ (a : ℝ) (n : ℕ), 1 ≤ n →
    derivative (laguerre a n) = -laguerre (a+1) (n-1)

end JointExpansions.AN14.Specs

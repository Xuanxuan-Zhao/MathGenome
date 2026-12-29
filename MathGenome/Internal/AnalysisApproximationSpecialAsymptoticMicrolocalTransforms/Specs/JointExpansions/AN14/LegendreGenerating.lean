import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.Jacobi
import Mathlib.Analysis.Analytic.Basic

open Specs.JointExpansions.AN13
namespace Specs.JointExpansions.AN14

def legendreGeneratingType : Prop :=
  ∀ x : ℝ, |x| ≤ 1 →
    let G := fun t : ℂ => (1 - 2 * (x : ℂ) * t + t^2) ^ (-(1 : ℂ)/2)
    AnalyticOnNhd ℂ G (Metric.ball 0 1) ∧ G 0 = 1 ∧
      ∀ t : ℂ, ‖t‖ < 1 → HasSum (fun n : ℕ => Complex.ofReal ((legendre n).eval x) * t^n) (G t)

def legendreRecurrenceType : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ,
    (n + 1 : ℝ) * (legendre (n+1)).eval x =
      (2 * n + 1) * x * (legendre n).eval x - n * (legendre (n-1)).eval x

end Specs.JointExpansions.AN14

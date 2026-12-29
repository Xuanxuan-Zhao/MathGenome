import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.HermiteRodrigues

open Polynomial
noncomputable section
namespace JointExpansions.AN14.Specs

def hermitePhys_generating : Prop :=
  ∀ (x : ℝ) (t : ℂ), HasSum
    (fun n : ℕ => Complex.ofReal ((hermitePhys n).eval x) * t^n / n.factorial)
    (Complex.exp (2 * (x : ℂ) * t - t^2))

def hermitePhys_branch : Prop :=
  ∀ x : ℝ, AnalyticAt ℂ (fun t : ℂ => Complex.exp (2 * (x : ℂ) * t - t^2)) 0 ∧
    Complex.exp (2 * (x : ℂ) * 0 - (0 : ℂ)^2) = 1

def hermitePhys_derivative : Prop :=
  ∀ n : ℕ, 1 ≤ n → derivative (hermitePhys n) = C (2 * (n : ℝ)) * hermitePhys (n-1)

def hermitePhys_recurrence : Prop :=
  ∀ n : ℕ, 1 ≤ n → hermitePhys (n+1) =
    C 2 * X * hermitePhys n - C (2 * (n : ℝ)) * hermitePhys (n-1)

end JointExpansions.AN14.Specs

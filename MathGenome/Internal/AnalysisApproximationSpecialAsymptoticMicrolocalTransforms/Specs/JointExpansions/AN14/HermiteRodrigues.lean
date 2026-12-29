import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Polynomial

open MeasureTheory Polynomial Real
noncomputable section
namespace JointExpansions.AN14

def hermitePhys : ℕ → ℝ[X]
  | 0 => 1
  | n+1 => C 2 * X * hermitePhys n - derivative (hermitePhys n)

namespace Specs

def hermitePhys_rodrigues : Prop :=
  ∀ (n : ℕ) (x : ℝ), (hermitePhys n).eval x =
    (-1)^n * exp (x^2) * iteratedDeriv n (fun t : ℝ => exp (-(t^2))) x

def hermitePhys_degree : Prop :=
  ∀ n : ℕ, (hermitePhys n).degree = n ∧ (hermitePhys n).leadingCoeff = 2^n

def gaussian_integrable : Prop :=
  ∀ q : ℝ[X], Integrable (fun x : ℝ => q.eval x * exp (-(x^2)))

def hermitePhys_pairing : Prop :=
  ∀ (n : ℕ) (q : ℝ[X]),
    (∫ x : ℝ, (hermitePhys n).eval x * q.eval x * exp (-(x^2))) =
    ∫ x : ℝ, (derivative^[n] q).eval x * exp (-(x^2))

def hermitePhys_pairing_complex : Prop :=
  ∀ (n : ℕ) (q : ℂ[X]),
    (∫ x : ℝ, Complex.ofReal ((hermitePhys n).eval x) * q.eval (x : ℂ) * (exp (-(x^2)) : ℂ)) =
    ∫ x : ℝ, (derivative^[n] q).eval (x : ℂ) * (exp (-(x^2)) : ℂ)

def hermitePhys_orthogonal : Prop :=
  ∀ m n : ℕ, m ≠ n →
    (∫ x : ℝ, (hermitePhys m).eval x * (hermitePhys n).eval x * exp (-(x^2))) = 0

def hermitePhys_norm : Prop :=
  ∀ n : ℕ, (∫ x : ℝ, ((hermitePhys n).eval x)^2 * exp (-(x^2))) =
    2^n * n.factorial * √π

end Specs
end JointExpansions.AN14

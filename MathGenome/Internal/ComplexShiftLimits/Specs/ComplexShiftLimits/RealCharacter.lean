import Mathlib.NumberTheory.LSeries.DirichletContinuation

open Classical

namespace ComplexShiftLimits.RealCharacterSpec

/-- The coefficient of the Dirichlet convolution of the constant-one
arithmetic function with the character extended by zero off the units. -/
noncomputable def coefficient {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  ∑ d ∈ n.divisors, χ (d : ZMod q)

abbrev coefficientType := type_of% @coefficient

/-- The combined local factor of the Riemann zeta function and the character L-function. -/
noncomputable def eulerFactor {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ)
    (p : Nat.Primes) : ℂ :=
  (1 - (p : ℂ) ^ (-s))⁻¹ * (1 - χ (p : ZMod q) * (p : ℂ) ^ (-s))⁻¹

abbrev eulerFactorType := type_of% @eulerFactor

/-- Real coefficients are nonnegative and are at least one on positive squares. -/
def coefficientBoundStatement : Prop :=
  ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
    (∀ a : ZMod q, (χ a).im = 0) → ∀ n : ℕ, 0 < n →
      (coefficient χ n).im = 0 ∧
        (if IsSquare n then 1 else 0) ≤ (coefficient χ n).re

/-- The divisor coefficients give the Dirichlet series on its half-plane of convergence. -/
def productSeriesStatement : Prop :=
  ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ), 1 < s.re →
    HasSum (fun n : ℕ => coefficient χ n / (n : ℂ) ^ s) (riemannZeta s * χ.LFunction s)

/-- The same product is the convergent Euler product over all primes. -/
def eulerProductStatement : Prop :=
  ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ), 1 < s.re →
    HasProd (eulerFactor χ s) (riemannZeta s * χ.LFunction s)

/-- Local factors for the three possible values of a real character at a prime. -/
def eulerFactorValuesStatement : Prop :=
  ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) (p : Nat.Primes),
    (χ (p : ZMod q) = -1 → eulerFactor χ s p = (1 - (p : ℂ) ^ (-(2 * s)))⁻¹) ∧
    (χ (p : ZMod q) = 0 → eulerFactor χ s p = (1 - (p : ℂ) ^ (-s))⁻¹) ∧
    (χ (p : ZMod q) = 1 → eulerFactor χ s p = ((1 - (p : ℂ) ^ (-s)) ^ 2)⁻¹)

/-- The reciprocal sum of the primes with character value one diverges. -/
def primeReciprocalDivergesStatement : Prop :=
  ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
    (∀ a : ZMod q, (χ a).im = 0) → χ ≠ 1 →
      ¬ Summable (fun p : ℕ => (if p.Prime ∧ χ (p : ZMod q) = 1 then 1 else 0) / (p : ℝ))

end ComplexShiftLimits.RealCharacterSpec

import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Base
import Mathlib.NumberTheory.Chebyshev

open scoped BigOperators Nat.Prime

namespace LocalUniformity.OrdinarySpec

/-- The single prime number theorem input in C.2, with real upper cutoff. -/
def PsiPowerSaving (ρ : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x →
    |Chebyshev.psi x - x| ≤ C * x ^ (1 - ρ) * Real.log (3 * x) ^ 2

def psiBoundStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x → Chebyshev.psi x ≤ C * x

def piBoundStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
    (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ C * (x / Real.log x)

def weightedMertensStatement : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x →
    |(∑ p ∈ primesUpTo x, Real.log (p : ℝ) / (p : ℝ)) - Real.log x| ≤ C

def reciprocalMertensStatement : Prop :=
  ∃ B C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x →
    |(∑ p ∈ primesUpTo x, (p : ℝ)⁻¹) - Real.log (Real.log x) - B| ≤ C / Real.log x

def primeProductStatement : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
    let prod := ∏ p ∈ primesUpTo x, (1 - (p : ℝ)⁻¹)
    c / Real.log x ≤ prod ∧ prod ≤ C / Real.log x

/-- The closed band [P,2P] includes a prime at either endpoint. -/
def dyadicPrimesStatement : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 16 → PsiPowerSaving ρ →
    ∃ c C P₀ : ℝ, 0 < c ∧ 0 < C ∧ 2 ≤ P₀ ∧ ∀ P : ℝ, P₀ ≤ P →
      let count := ((primesUpTo (2 * P)).filter (fun p : ℕ => P ≤ (p : ℝ))).card
      c * (P / Real.log P) ≤ (count : ℝ) ∧ (count : ℝ) ≤ C * (P / Real.log P)

def primeTailStatement : Prop :=
  ∀ a : ℝ, 0 < a → ∃ C : ℝ, 0 < C ∧
    ∀ y u : ℝ, 1 ≤ y → 0 < u → u ≤ 1 → a ≤ u * Real.log y →
      let terms : ℕ → ℝ := fun p =>
        if p.Prime ∧ y < (p : ℝ) then (p : ℝ) ^ (-1 - u) else 0
      Summable terms ∧ (∑' p, terms p) ≤ C

/-- A signed parameter v covers both signs with a single uniform constant.
At zero the minimum is interpreted as the logarithmic bound. -/
def weightedMangoldtStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ Z v : ℝ, 1 ≤ Z → |v| ≤ 1 / 2 →
    (∑ n ∈ Finset.Ioc 0 ⌊Z⌋₊, ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-1 + v)) ≤
      C * max 1 (Z ^ v) * (if v = 0 then Real.log (2 * Z) else
        min (Real.log (2 * Z)) (1 / |v|))

end LocalUniformity.OrdinarySpec

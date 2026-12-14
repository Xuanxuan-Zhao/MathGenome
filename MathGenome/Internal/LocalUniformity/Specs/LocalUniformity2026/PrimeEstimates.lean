import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Ordinary
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Width

namespace LocalUniformity.PrimeEstimatesSpec

/-- The inclusive Mangoldt sum at every real cutoff x ≥ 2, with the
width in the paper and with its permitted smaller positive choices. -/
def psiPowerSavingStatement : Prop :=
  ∀ Δ : ℝ, 0 < Δ → Δ ≤ WidthSpec.delta →
    OrdinarySpec.PsiPowerSaving (WidthSpec.rho0 Δ)

/-- Mertens' estimate with a constant independent of the real cutoff. -/
abbrev reciprocalMertensStatement : Prop := OrdinarySpec.reciprocalMertensStatement

/-- Two-sided bounds for the Euler product over primes up to the cutoff. -/
abbrev primeProductStatement : Prop := OrdinarySpec.primeProductStatement

/-- Two-sided bounds for the number of primes in the closed interval [P, 2P]. -/
def dyadicPrimesStatement : Prop :=
  ∃ c C P₀ : ℝ, 0 < c ∧ 0 < C ∧ 2 ≤ P₀ ∧ ∀ P : ℝ, P₀ ≤ P →
    let count := ((primesUpTo (2 * P)).filter (fun p : ℕ => P ≤ (p : ℝ))).card
    c * (P / Real.log P) ≤ (count : ℝ) ∧ (count : ℝ) ≤ C * (P / Real.log P)

end LocalUniformity.PrimeEstimatesSpec

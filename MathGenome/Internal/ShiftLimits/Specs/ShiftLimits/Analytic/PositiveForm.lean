import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.KernelDefs

open scoped BigOperators

namespace ShiftLimits.Analytic.PositiveForm.Spec

/-- The direct prime-power quadratic form bound from Appendix B. -/
def positiveFormBound : Prop :=
  ∃ C P₀ : ℝ, 0 < C ∧ 2 ≤ P₀ ∧
    ∀ (P : ℝ), P₀ ≤ P →
      ∀ {q J : ℕ} [NeZero q] (V : ℝ)
        (χ : Fin J → DirichletCharacter ℂ q) (t : Fin J → ℝ),
        (∀ j, |t j| ≤ V) →
        (∀ j k, j ≠ k → χ j = χ k → 1 ≤ |t j - t k|) →
        Real.log (2 * (q : ℝ) * (3 + 2 * V)) ≤ P ^ ((4 : ℝ) / 100000000) →
        (J : ℝ) ≤ P ^ ((4 : ℝ) / 100000000) →
        ∀ d : Fin J → ℂ, let m := ⌊Real.log P⌋₊
          (∑' pa : Nat.Primes × ℕ+,
            (Real.log (((pa.1 : ℕ) ^ (pa.2 : ℕ) : ℕ) : ℝ) ^ m /
              (((pa.2 : ℕ) : ℝ) * (m.factorial : ℝ) *
                ((pa.1 : ℕ) : ℝ) ^ (2 * (pa.2 : ℕ)))) *
            ‖∑ j, d j * χ j ((pa.1 : ℕ) ^ (pa.2 : ℕ) : ℕ) *
              LocalUniformity.archimedeanTwist ((pa.2 : ℕ) * t j) (pa.1 : ℕ)‖ ^ 2) ≤
            C / (m : ℝ) * ∑ j, ‖d j‖ ^ 2

/-- The unlocalized mean square for one coefficient vector on the prime band.
The two endpoint switches act independently. -/
def sparseMeanSquare : Prop :=
  ∃ C P₀ : ℝ, 0 < C ∧ 2 ≤ P₀ ∧
    ∀ (P : ℝ), P₀ ≤ P →
      ∀ {q J : ℕ} [NeZero q] (V : ℝ)
        (χ : Fin J → DirichletCharacter ℂ q) (t : Fin J → ℝ),
        (∀ j, |t j| ≤ V) →
        (∀ j k, j ≠ k → χ j = χ k → 1 ≤ |t j - t k|) →
        Real.log (2 * (q : ℝ) * (3 + 2 * V)) ≤ P ^ ((4 : ℝ) / 100000000) →
        (J : ℝ) ≤ P ^ ((4 : ℝ) / 100000000) →
        ∀ (left right : Bool) (c : ℕ → ℂ),
          let primes := OrdinaryV89.primeBand P left right
          (∀ p ∈ primes, ‖c p‖ ≤ 1) →
          (∑ j, ‖(∑ p ∈ primes, c p * χ j p *
            ((p : ℂ) ^ ((t j : ℂ) * Complex.I))) / (primes.card : ℂ)‖ ^ 2) ≤
            C * Real.sqrt (Real.log P)

end ShiftLimits.Analytic.PositiveForm.Spec

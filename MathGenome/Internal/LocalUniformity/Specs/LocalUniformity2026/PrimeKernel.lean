import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Ginv
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.StripDeriv

open Set
open scoped ContDiff Classical

namespace LocalUniformity.PrimeKernelSpec

/-- The logarithmically weighted smooth sum over the rational primes. -/
noncomputable def primeSum (Φ : ℝ → ℂ) {q : ℕ} (χ : DirichletCharacter ℂ q)
    (P w : ℝ) : ℂ :=
  ∑' p : ℕ, if p.Prime then
    Φ ((p : ℝ) / P) * (Real.log p : ℂ) * χ p *
      (p : ℂ) ^ ((w : ℂ) * Complex.I) else 0

abbrev primeSumType := (ℝ → ℂ) → ∀ {q : ℕ}, DirichletCharacter ℂ q → ℝ → ℝ → ℂ

noncomputable def poleTerm (Φ : ℝ → ℂ) {q : ℕ} (χ : DirichletCharacter ℂ q)
    (P w : ℝ) : ℂ :=
  (if χ = 1 then (1 : ℂ) else 0) * (P : ℂ) ^ (1 + (w : ℂ) * Complex.I) *
    GinvSpec.mellinTransform Φ (1 + (w : ℂ) * Complex.I)

def smoothedEstimateStatement : Prop :=
  ∀ Δ : ℝ, 0 < Δ → Δ ≤ WidthSpec.delta →
  ∀ Φ : ℝ → ℂ, ContDiff ℝ ∞ Φ → HasCompactSupport Φ →
    tsupport Φ ⊆ Ioo (1 / 2 : ℝ) 3 →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (P w : ℝ), 2 ≤ P →
      ‖primeSum Φ χ P w - poleTerm Φ χ P w‖ ≤
        C * (P ^ (1 - WidthSpec.rho0 Δ) * Real.log (2 * q * (3 + |w|)) +
          Real.sqrt P * Real.log (2 * P) ^ 2)

def poleDecayStatement : Prop :=
  ∀ Φ : ℝ → ℂ, ContDiff ℝ ∞ Φ → HasCompactSupport Φ →
    tsupport Φ ⊆ Ioo (1 / 2 : ℝ) 3 →
    ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) [NeZero q]
      (χ : DirichletCharacter ℂ q) (P w : ℝ), 2 ≤ P →
        ‖poleTerm Φ χ P w‖ ≤ C * (P / (1 + |w|) ^ j)

end LocalUniformity.PrimeKernelSpec

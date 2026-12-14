import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ResultZ
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZPeriodic

open MeasureTheory
open scoped Classical

namespace LocalUniformity.StripDerivSpec

noncomputable section

/-- The factors removed on inducing a character to modulus q. -/
def removedFactors {m : ℕ} [NeZero m] (ψ : DirichletCharacter ℂ m)
    (q : ℕ) (s : ℂ) : ℂ :=
  ∏ p ∈ q.primeFactors, (1 - ψ p * (p : ℂ) ^ (-s))

/-- Multiply away the simple pole for principal characters. -/
def poleRemoved {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : ℂ → ℂ :=
  if χ = 1 then DirichletCharacter.LFunctionTrivChar₁ q else χ.LFunction

/-- The pole-subtracted negative logarithmic derivative, including its value at one. -/
def regularizedDerivative {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  -deriv (poleRemoved χ) s / poleRemoved χ s

abbrev removedFactorsType := ∀ {m : ℕ} [NeZero m], DirichletCharacter ℂ m → ℕ → ℂ → ℂ

abbrev poleRemovedType := ∀ {q : ℕ} [NeZero q], DirichletCharacter ℂ q → ℂ → ℂ

abbrev regularizedDerivativeType := poleRemovedType

def inducedFactorsStatement : Prop :=
  ∀ (m q : ℕ) [NeZero m] [NeZero q] (h : m ∣ q) (ψ : DirichletCharacter ℂ m)
    (s : ℂ), (ψ ≠ 1 ∨ s ≠ 1) →
    (DirichletCharacter.changeLevel h ψ).LFunction s = ψ.LFunction s * removedFactors ψ q s

def factorBoundsStatement : Prop :=
  ∀ (m q : ℕ) [NeZero m] [NeZero q] (ψ : DirichletCharacter ℂ m) (s : ℂ),
    0 < s.re → removedFactors ψ q s ≠ 0 ∧
      ‖removedFactors ψ q s‖ ≤ (2 : ℝ) ^ q.primeFactors.card ∧
      (2 : ℕ) ^ q.primeFactors.card ≤ q

def nonprincipalStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
    ∀ s : ℂ, 0 < s.re →
      χ.LFunction s =
        s * (∫ u in Set.Ioi (1 : ℝ),
          ZPeriodic.partialSum (characterSequence χ) u * (u : ℂ) ^ (-(s + 1))) ∧
      ‖χ.LFunction s‖ ≤ C * q * ‖s‖ / s.re

def principalStatement : Prop :=
  (∀ s : ℂ, 0 < s.re → s ≠ 1 →
    riemannZeta s = s / (s - 1) -
      s * (∫ u in Set.Ioi (1 : ℝ), ((u - (⌊u⌋₊ : ℝ)) : ℂ) * (u : ℂ) ^ (-(s + 1)))) ∧
  (∀ (q : ℕ) [NeZero q] (s : ℂ), s ≠ 1 →
    (1 : DirichletCharacter ℂ q).LFunction s =
      removedFactors (1 : DirichletCharacter ℂ 1) q s * riemannZeta s) ∧
  (∀ (q : ℕ) [NeZero q],
    let R := poleRemoved (1 : DirichletCharacter ℂ q)
    Differentiable ℂ R ∧ R 1 ≠ 0 ∧
      (∀ s : ℂ, s ≠ 1 → R s = (s - 1) * (1 : DirichletCharacter ℂ q).LFunction s))

def nonvanishingStatement : Prop :=
  ∀ Δ : ℝ, 0 < Δ → Δ ≤ WidthSpec.delta →
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ), 1 - Δ < s.re →
      poleRemoved χ s ≠ 0 ∧
      ((χ ≠ 1 ∨ s ≠ 1) → χ.LFunction s ≠ 0)

/-- Uniform in the modulus, the character and the height, for each fixed width. -/
def stripBoundStatement : Prop :=
  ∀ Δ : ℝ, 0 < Δ → Δ ≤ WidthSpec.delta →
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      (∀ s : ℂ, 1 - Δ < s.re → DifferentiableAt ℂ (regularizedDerivative χ) s) ∧
      (∀ s : ℂ, 1 - Δ < s.re → (χ ≠ 1 ∨ s ≠ 1) →
        regularizedDerivative χ s =
          -deriv χ.LFunction s / χ.LFunction s -
            (if χ = 1 then (1 : ℂ) else 0) / (s - 1)) ∧
      ∀ s : ℂ, 1 - WidthSpec.rho0 Δ ≤ s.re → s.re ≤ 2 →
        ‖regularizedDerivative χ s‖ ≤ C * Real.log (2 * q * (3 + |s.im|))

end
end LocalUniformity.StripDerivSpec

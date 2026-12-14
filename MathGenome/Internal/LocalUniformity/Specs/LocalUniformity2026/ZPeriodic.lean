import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Base
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory
open scoped BigOperators

namespace LocalUniformity.ZPeriodic

noncomputable section

/-- Period mean over the positive representatives. -/
def periodMean (a : ℕ → ℂ) (q : ℕ) : ℂ :=
  (∑ n ∈ initialSegment q, a n) / (q : ℂ)

/-- The endpoint is included and the coefficient at zero is ignored. -/
def partialSum (a : ℕ → ℂ) (u : ℝ) : ℂ :=
  ∑ n ∈ initialSegment ⌊u⌋₊, a n

def remainder (a : ℕ → ℂ) (q : ℕ) (u : ℝ) : ℂ :=
  partialSum a u - periodMean a q * (u : ℂ)

def kernel (a : ℕ → ℂ) (q : ℕ) (s : ℂ) (u : ℝ) : ℂ :=
  remainder a q u * (u : ℂ) ^ (-(s + 1))

def integralRemainder (a : ℕ → ℂ) (q : ℕ) (s : ℂ) : ℂ :=
  ∫ u in Set.Ioi (1 : ℝ), kernel a q s u

def continuation (a : ℕ → ℂ) (q : ℕ) (s : ℂ) : ℂ :=
  periodMean a q * s / (s - 1) + s * integralRemainder a q s

end

/-- Periodicity on the positive integers, with the value at zero immaterial. -/
def PositivePeriodic (a : ℕ → ℂ) (q : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → a (n + q) = a n

namespace Spec

def boundedRemainder : Prop :=
  ∀ (a : ℕ → ℂ) (q : ℕ), 0 < q → PositivePeriodic a q →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, 1 ≤ u → ‖remainder a q u‖ ≤ C

def normalConvergence : Prop :=
  ∀ (a : ℕ → ℂ) (q : ℕ), 0 < q → PositivePeriodic a q →
    ∀ δ : ℝ, 0 < δ → ∃ g : ℝ → ℝ, IntegrableOn g (Set.Ioi 1) ∧
      ∀ s : ℂ, δ ≤ s.re → IntegrableOn (kernel a q s) (Set.Ioi 1) ∧
        ∀ u : ℝ, 1 < u → ‖kernel a q s u‖ ≤ g u

def holomorphicIntegral : Prop :=
  ∀ (a : ℕ → ℂ) (q : ℕ), 0 < q → PositivePeriodic a q →
    ∀ s : ℂ, 0 < s.re → DifferentiableAt ℂ (integralRemainder a q) s

def seriesFormula : Prop :=
  ∀ (a : ℕ → ℂ) (q : ℕ), 0 < q → PositivePeriodic a q →
    ∀ s : ℂ, 1 < s.re → LSeriesSummable a s ∧ LSeries a s = continuation a q s

def nonprincipalMean : Prop :=
  ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
    periodMean (characterSequence χ) q = 0

def principalMean : Prop :=
  ∀ (q : ℕ) [NeZero q], ∃ m : ℝ, 0 < m ∧
    periodMean (characterSequence (1 : DirichletCharacter ℂ q)) q = (m : ℂ)

def characterContinuation : Prop :=
  ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
    0 < s.re → (s ≠ 1 ∨ χ ≠ 1) →
    χ.LFunction s = continuation (characterSequence χ) q s

def principalSimplePole : Prop :=
  ∀ (q : ℕ) [NeZero q], ∃ R : ℂ → ℂ,
    (∀ s : ℂ, 0 < s.re → DifferentiableAt ℂ R s) ∧
    (∀ s : ℂ, 0 < s.re → s ≠ 1 →
      R s = (s - 1) * (1 : DirichletCharacter ℂ q).LFunction s) ∧
    R 1 = periodMean (characterSequence (1 : DirichletCharacter ℂ q)) q ∧ R 1 ≠ 0

end Spec
end LocalUniformity.ZPeriodic

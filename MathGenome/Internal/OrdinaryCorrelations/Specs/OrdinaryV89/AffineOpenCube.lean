import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineConvolutions
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CubesDefs
import Mathlib.Data.Nat.Factorial.Basic

open scoped BigOperators

namespace OrdinaryV89.AffineOpenCubeSpec

open AffineConvolutionsSpec (oddPart reverseCoefficient unitPhase)

noncomputable section

/-- The absolute contribution of the divisors above the truncation point. -/
def divisorTail (g : ArithmeticSequence) (D u : ℕ) : ℝ :=
  ∑ d ∈ u.divisors.filter (D < ·), ‖g d‖

def divisorTailType := ArithmeticSequence → ℕ → ℕ → ℝ

def oddPartCubeStatement : Prop :=
  ∀ (s m n : ℕ), 2 ≤ s → 0 < m → 0 < n →
    ∀ b : ArithmeticSequence, OneBounded b → A s m (oddPart b) n ≤ A s m b n

/-- The base expansion for the reverse convolution, equation (openv). For
positive d, `(n + (d - 1)) / d` is the ceiling of n/d. -/
def openCubeStatement : Prop :=
  ∀ (s : ℕ), 2 ≤ s → ∃ C : ℝ, 0 < C ∧
    ∀ (D m n : ℕ), 0 < D → 0 < m → 0 < n →
    ∀ b : ArithmeticSequence, OneBounded b → Multiplicative b →
    let M := D.factorial * m
    let g := reverseCoefficient b
    A s M (unitPhase b) n ^ (2 ^ s : ℕ) ≤
      C * ((∑ d ∈ Finset.Icc 1 D, ‖g d‖ / (d : ℝ) *
            A s (M / d) (oddPart b) ((n + (d - 1)) / d)) +
        (1 / (M : ℝ)) * ∑ i ∈ Finset.range M, divisorTail g D (n + i))

/-- The marked row has exactly M/d entries and splits into complete
blocks of length m, as in equation (openg). -/
def openRowStatement : Prop :=
  ∀ (s : ℕ), 2 ≤ s → ∃ C : ℝ, 0 < C ∧
    ∀ (D m n d : ℕ), 0 < D → 0 < m → 0 < n → 0 < d → d ≤ D →
    ∀ b : ArithmeticSequence, OneBounded b →
    let M := D.factorial * m
    let a := (n + (d - 1)) / d
    A s (M / d) (oddPart b) a ^ (2 ^ s : ℕ) ≤
      C * (((m : ℝ) * (d : ℝ)) / (M : ℝ) *
        ∑ j ∈ Finset.range (M / (m * d)), A s m b (a + j * m))

end
end OrdinaryV89.AffineOpenCubeSpec

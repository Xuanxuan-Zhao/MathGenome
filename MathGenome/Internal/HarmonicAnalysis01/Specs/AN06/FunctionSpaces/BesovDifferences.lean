import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.FunctionSpaces.DifferenceNorm
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.FunctionSpaces.DyadicPieces

open scoped ENNReal

namespace Specs.AN06.FunctionSpaces

open Specs.AN06.Fourier

/-- Finite Besov norm characterizes regular distributions whose first-difference
expression is finite. -/
def besovIffContinuousDifferenceNormType : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ (χ : DyadicCutoff d) (s : ℝ), 0 < s → s < 1 →
    ∀ (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (u : Tempered.Distribution d),
      Besov χ s p q u ↔ ∃ f : EuclideanLp d p,
        Tempered.regularLp f = u ∧ continuousDifferenceNorm s q f < ∞

/-- The two expressions on regular distributions bound one another with
finite positive constants independent of the input class. -/
def besovContinuousDifferenceNormEquivType : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ (χ : DyadicCutoff d) (s : ℝ), 0 < s → s < 1 →
    ∀ (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)],
      ∃ A B : ℝ≥0∞, 0 < A ∧ A < ∞ ∧ 0 < B ∧ B < ∞ ∧
        ∀ f : EuclideanLp d p,
          besovNorm χ s p q (Tempered.regularLp f) ≤ A * continuousDifferenceNorm s q f ∧
          continuousDifferenceNorm s q f ≤ B * besovNorm χ s p q (Tempered.regularLp f)

/-- Any two admissible cutoffs define the same Besov space. -/
def besovCutoffIndependentType : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ (χ ψ : DyadicCutoff d) (s : ℝ), 0 < s → s < 1 →
    ∀ (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (u : Tempered.Distribution d),
      Besov χ s p q u ↔ Besov ψ s p q u

end Specs.AN06.FunctionSpaces

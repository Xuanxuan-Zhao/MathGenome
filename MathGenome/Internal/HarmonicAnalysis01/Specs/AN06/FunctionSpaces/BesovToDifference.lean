import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.FunctionSpaces.DyadicPieces
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.FunctionSpaces.DifferenceNorm

open scoped ENNReal

namespace Specs.AN06.FunctionSpaces

open Specs.AN06.Fourier

/-- The Besov expression controls the first-difference expression of the
regular representative, including both infinite-exponent endpoints. -/
def besovToDifferenceType : Prop :=
  ∀ {d : ℕ} (_hd : 0 < d) (χ : DyadicCutoff d) (s : ℝ) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)], 0 < s → s < 1 →
    ∃ C : ℝ≥0∞, 0 < C ∧ C < ∞ ∧
      ∀ u : Tempered.Distribution d, besovNorm χ s p q u < ∞ →
        ∃ f : EuclideanLp d p, Tempered.regularLp f = u ∧
          continuousDifferenceNorm s q f ≤ C * besovNorm χ s p q u

end Specs.AN06.FunctionSpaces

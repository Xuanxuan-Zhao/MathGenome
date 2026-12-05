import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.FunctionSpaces.DifferenceNorm
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.FunctionSpaces.DyadicPieces

open scoped ENNReal

namespace Specs.AN06.FunctionSpaces

/-- First differences control the inhomogeneous Besov expression of the
regular distribution associated to an (L^p) class. -/
def besovNormLeContinuousDifferenceNormType : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ (χ : DyadicCutoff d) (s : ℝ), 0 < s → s < 1 →
    ∀ (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)],
      ∃ C : ℝ≥0∞, 0 < C ∧ C < ∞ ∧ ∀ f : EuclideanLp d p,
        besovNorm χ s p q (Fourier.Tempered.regularLp f) ≤
          C * continuousDifferenceNorm s q f

end Specs.AN06.FunctionSpaces

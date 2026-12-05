import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Scales.DyadicNorms
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Scales.HigherDifferenceNorm

open scoped ENNReal

namespace Specs.FourierAN06.Scales.HigherDifference

/-- The difference expression controls the inhomogeneous Besov norm of the regular
distribution represented by an (L^p) function. -/
def besovNormLeContinuousNormType : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ (r : InhomogeneousResolution d) (m : ℕ) (s : ℝ)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)], 0 < m → 0 < s → s < m → 1 ≤ q →
    ∃ C : ℝ≥0∞, 1 ≤ C ∧ C < ∞ ∧
      ∀ f : EuclideanLp d p,
        inhomogeneousBesovNorm r s p q (Specs.AN06.Fourier.Tempered.regularLp f) ≤
          C * continuousNorm m s q f

end Specs.FourierAN06.Scales.HigherDifference

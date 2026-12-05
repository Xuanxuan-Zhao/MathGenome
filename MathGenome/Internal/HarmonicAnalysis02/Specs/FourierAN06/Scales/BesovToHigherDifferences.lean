import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Scales.DyadicReconstruction
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Scales.HigherDifferenceNorm

open MeasureTheory
open scoped ENNReal

namespace Specs.FourierAN06.Scales

open Specs.AN06.Fourier

/-- The upper estimate in AN06-D04-10, including reconstruction in the
Lebesgue space and uniqueness of the regular representative. -/
def besovToHigherDifferencesType : Prop :=
  ∀ {d : ℕ}, 0 < d →
  ∀ (r : InhomogeneousResolution d) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (m : ℕ) (s : ℝ), 0 < m → 0 < s → s < m →
    ∃ C : ℝ≥0∞, 0 < C ∧ C < ∞ ∧
      ∀ T : Tempered.Distribution d, inhomogeneousBesovNorm r s p q T < ∞ →
        ∃ (f : HigherDifference.EuclideanLp d p)
          (g : ℕ → HigherDifference.EuclideanLp d p),
          (∀ j, (g j : Euclidean d → ℂ) =ᵐ[volume] inhomogeneousBlockFun r j T) ∧
          Summable (fun j => ‖g j‖) ∧ HasSum g f ∧
          Tempered.regularLp f = T ∧
          (∀ u : HigherDifference.EuclideanLp d p, Tempered.regularLp u = T → u = f) ∧
          HigherDifference.continuousNorm m s q f ≤ C * inhomogeneousBesovNorm r s p q T

end Specs.FourierAN06.Scales

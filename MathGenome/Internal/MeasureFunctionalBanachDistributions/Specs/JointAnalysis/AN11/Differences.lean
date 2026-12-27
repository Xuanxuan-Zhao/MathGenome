import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C06_01
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Scales.HigherDifferenceNorm

open scoped ENNReal
open Specs.AN06.Fourier Specs.FourierAN06.Scales
open Specs.FourierAN06.Scales.HigherDifference (EuclideanLp continuousNorm)
namespace Specs.JointAnalysis.AN11.Differences

/-- Uniform comparison on regular distributions and identification of all finite
Besov distributions. Uniqueness is among all Lp classes representing T. -/
def Characterization {d : ℕ} (r : InhomogeneousResolution d) (s : ℝ)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (m : ℕ) : Prop :=
  (∃ A B : ℝ≥0∞, 0 < A ∧ A < ∞ ∧ 0 < B ∧ B < ∞ ∧
    ∀ f : EuclideanLp d p,
      inhomogeneousBesovNorm r s p q (Tempered.regularLp f) ≤ A * continuousNorm m s q f ∧
      continuousNorm m s q f ≤ B * inhomogeneousBesovNorm r s p q (Tempered.regularLp f)) ∧
  (∀ T : Tempered.Distribution d, T ∈ InhomogeneousBesov r s p q ↔
    ∃ f : EuclideanLp d p, Tempered.regularLp f = T ∧ continuousNorm m s q f < ∞ ∧
      ∀ g : EuclideanLp d p, Tempered.regularLp g = T → g = f)

def higherDifferencesType : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ (r : InhomogeneousResolution d) (s : ℝ)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (m : ℕ),
    0 < s → s < m → Characterization r s p q m

def diagonalDifferencesType : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ (r : InhomogeneousResolution d) (s : ℝ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)], p < ∞ → ∀ m : ℕ,
    0 < s → s < m → Characterization r s p p m

def firstDifferencesType : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ (r : InhomogeneousResolution d) (s : ℝ)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)],
    0 < s → s < 1 → Characterization r s p q 1

end Specs.JointAnalysis.AN11.Differences

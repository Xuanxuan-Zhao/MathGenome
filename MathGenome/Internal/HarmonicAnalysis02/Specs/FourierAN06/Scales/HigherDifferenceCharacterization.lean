import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Scales.DyadicNorms
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Scales.HigherDifferenceNorm
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

open MeasureTheory
open scoped ENNReal BoundedContinuousFunction

namespace Specs.FourierAN06.Scales

open Specs.AN06.Fourier
open HigherDifference (EuclideanLp continuousNorm)

noncomputable section

/-- The regular distribution associated with a bounded continuous function is
obtained from its Lebesgue (L∞) class. -/
def boundedContinuousToLp {d : ℕ} (F : Euclidean d →ᵇ ℂ) : EuclideanLp d ∞ :=
  (F.memLp_top (μ := volume)).toLp F

/-- The global Hölder seminorm, expressed as an extended supremum over distinct points. -/
def holderSeminorm {d : ℕ} (s : ℝ) (F : Euclidean d →ᵇ ℂ) : ℝ≥0∞ :=
  ⨆ (x : Euclidean d) (y : Euclidean d) (_ : x ≠ y),
    ‖F x - F y‖ₑ / ENNReal.ofReal (dist x y ^ s)

/-- The usual supremum norm plus the global Hölder seminorm. -/
def holderNorm {d : ℕ} (s : ℝ) (F : Euclidean d →ᵇ ℂ) : ℝ≥0∞ :=
  ‖F‖ₑ + holderSeminorm s F

abbrev boundedContinuousToLpType := type_of% (@boundedContinuousToLp)
abbrev holderSeminormType := type_of% (@holderSeminorm)
abbrev holderNormType := type_of% (@holderNorm)

/-- Higher differences characterize the inhomogeneous Besov space with equivalent
norms, including both supremum exponents. -/
def higherDifferenceCharacterizationType : Prop :=
  ∀ {d : ℕ}, 0 < d →
  ∀ (r : InhomogeneousResolution d) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (m : ℕ) (s : ℝ), 0 < m → 0 < s → s < m →
    ∃ A B : ℝ≥0∞, 0 < A ∧ A < ∞ ∧ 0 < B ∧ B < ∞ ∧
      (∀ f : EuclideanLp d p,
        inhomogeneousBesovNorm r s p q (Tempered.regularLp f) ≤ A * continuousNorm m s q f ∧
        continuousNorm m s q f ≤ B * inhomogeneousBesovNorm r s p q (Tempered.regularLp f)) ∧
      (∀ T : Tempered.Distribution d, T ∈ InhomogeneousBesov r s p q ↔
        ∃! f : EuclideanLp d p, Tempered.regularLp f = T ∧ continuousNorm m s q f < ∞)

/-- For (0 < s < 1), the endpoint space is the regular image of the bounded Hölder
functions. Every member has a unique bounded continuous representative. -/
def holderCharacterizationType : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ (r : InhomogeneousResolution d) (s : ℝ), 0 < s → s < 1 →
    ∃ A B : ℝ≥0∞, 0 < A ∧ A < ∞ ∧ 0 < B ∧ B < ∞ ∧
      (∀ F : Euclidean d →ᵇ ℂ,
        inhomogeneousBesovNorm r s ∞ ∞ (Tempered.regularLp (boundedContinuousToLp F)) ≤
          A * holderNorm s F ∧
        holderNorm s F ≤
          B * inhomogeneousBesovNorm r s ∞ ∞ (Tempered.regularLp (boundedContinuousToLp F))) ∧
      (∀ T : Tempered.Distribution d, T ∈ InhomogeneousBesov r s ∞ ∞ ↔
        ∃ F : Euclidean d →ᵇ ℂ, Tempered.regularLp (boundedContinuousToLp F) = T ∧
          holderNorm s F < ∞ ∧
          ∀ G : Euclidean d →ᵇ ℂ, Tempered.regularLp (boundedContinuousToLp G) = T → G = F)

end

end Specs.FourierAN06.Scales

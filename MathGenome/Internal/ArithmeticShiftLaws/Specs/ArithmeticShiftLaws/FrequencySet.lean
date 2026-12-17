import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.BinExperiment
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Sqrt

open scoped ENNReal InnerProductSpace
open MeasureTheory

namespace ArithmeticShiftLaws.FrequencySetSpec

open CoreSpec BinExperimentSpec

noncomputable section

/-- The scalar projection of the additive labels, at scale `η`. -/
def scaledContribution (P : Finset ℕ) {d : ℕ}
    (a : ℕ → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d))
    (η : ℝ) (m : ℕ) : ℝ :=
  ⟪u, primeContribution P a m⟫_ℝ / η

/-- The conditional mean of the phase in bin `b`. -/
def conditionalPhase (Q : Finset ℕ) (w : ℝ → ℝ) (Y : ℕ → ℝ) (t : ℝ) (b : ℤ) : ℂ :=
  ∑' m, (binConditional Q w b m).toReal • Complex.exp ((t * Y m : ℝ) * Complex.I)

/-- The probability-weighted squared norms of the conditional means. -/
def phaseEnergy (Q : Finset ℕ) (w : ℝ → ℝ) (Y : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑' b, (binMass Q w b).toReal * ‖conditionalPhase Q w Y t b‖ ^ 2

/-- The small-ball probability of the two scalar projections from the same bin. -/
def smallBall (Q : Finset ℕ) (w : ℝ → ℝ) (Y : ℕ → ℝ) : ℝ≥0∞ :=
  ∑' q : ℕ × ℤ × ℕ, if |Y q.1 - Y q.2.2| ≤ 1 then binJoint Q w q.1 q.2.1 q.2.2
    else 0

/-- Correlation with a test of the logarithm of the sampled integer. -/
def logTestMean (Q : Finset ℕ) (Y : ℕ → ℝ) (t : ℝ) (f : ℝ → ℂ) : ℂ :=
  ∑' m, (colourMass Q m).toReal •
    (Complex.exp ((t * Y m : ℝ) * Complex.I) * f (Real.log m))

def l2Norm (f : ℝ → ℂ) : ℝ :=
  Real.sqrt (∫ x : ℝ, ‖f x‖ ^ 2)

/-- Uniform quantitative detection in the single-colour experiment. -/
def frequencySetStatement : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (w : ℝ → ℝ), IsBinWindow w →
    ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧
      ∀ (N : ℕ) (P Q : Finset ℕ), 3 ≤ N → IsPrimeSet P → Q ⊆ P →
        (∀ p ∈ Q, p ≤ N) →
        ∀ (d : ℕ) (a : ℕ → EuclideanSpace ℝ (Fin d))
          (u : EuclideanSpace ℝ (Fin d)) (η : ℝ), 0 < η →
          let Y := scaledContribution P a u η
          ENNReal.ofReal δ ≤ smallBall Q w Y →
          ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Set.Icc (-1) 1 ∧
            ENNReal.ofReal (c * δ) ≤ volume E ∧
            ∀ t ∈ E, c * δ ≤ phaseEnergy Q w Y t ∧
              ∃ f : ℝ → ℂ, ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f ∧
                HasCompactSupport f ∧ (∀ x, ‖f x‖ ≤ 1) ∧
                c * δ ≤ ‖logTestMean Q Y t f‖ ∧
                l2Norm f + l2Norm (deriv f) ≤ C * Real.sqrt (Real.log N)

end

end ArithmeticShiftLaws.FrequencySetSpec

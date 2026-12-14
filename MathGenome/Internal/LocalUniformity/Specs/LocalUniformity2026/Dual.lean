import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.CompletionAverage
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Controlled

namespace LocalUniformity.DualSpec

noncomputable section

open scoped BigOperators

/-- The dual bound with the paper's real-length normalization. -/
def RealLengthEstimate (s : ℕ) (ζ Q : ℝ) (B : IntegerSequence) : Prop :=
  ∀ (I : ShortInterval) (b : IntegerSequence), 2 ≤ I.length →
    ‖I.average (fun n => b n * B n)‖ ≤
      ζ * ((∑ n ∈ I.integers, ‖b n‖) / I.length) + Q * CubeSpec.intervalGowers s I b

/-- The same bound with both averages divided by the number of integer points. -/
def IntegerCountEstimate (s : ℕ) (ζ Q : ℝ) (B : IntegerSequence) : Prop :=
  ∀ (I : ShortInterval) (b : IntegerSequence), I.integers.Nonempty →
    ‖finiteAverage I.integers (fun n => b n * B n)‖ ≤
      ζ * finiteAverage I.integers (fun n => ‖b n‖) + Q * CubeSpec.intervalGowers s I b

/-- The exponent depends only on the degree bound. A common coefficient works
for all tests with the indicated bounds, in particular for every trajectory on
a fixed model at fixed accuracy. -/
def quantitativeStatement.{u,v} : Prop :=
  ∀ d₀ : ℕ, ∃ C : ℕ, 0 < C ∧
    ∀ (D M ζ : ℝ), 0 ≤ D → 1 ≤ M → 0 < ζ → ζ < 1 →
      ∃ Q : ℝ, 0 < Q ∧ Q ≤ Real.exp ((1 + D + Real.log (2 * M / ζ)) ^ C) ∧
        ∀ B : IntegerSequence, ControlledSpec.HasTestBounds.{u,v} d₀ D M M B →
          RealLengthEstimate (max 2 (d₀ + 1)) ζ Q B ∧
          IntegerCountEstimate (max 2 (d₀ + 1)) ζ Q B

/-- For a common complexity and accuracy parameter the coefficient has
logarithm polynomial in that parameter. There is no interval scale hypothesis. -/
def parameterStatement.{u,v} : Prop :=
  ∀ (d₀ K : ℕ), ∃ C : ℕ, 0 < C ∧
    ∀ (A ζ : ℝ) (B : IntegerSequence), 2 ≤ A → 0 < ζ → ζ < 1 →
      ζ⁻¹ ≤ Real.exp (A ^ K) →
      ControlledSpec.HasTestBounds.{u,v} d₀ (A ^ K) (Real.exp (A ^ K)) (Real.exp (A ^ K)) B →
      RealLengthEstimate (max 2 (d₀ + 1)) ζ (Real.exp (A ^ C)) B ∧
      IntegerCountEstimate (max 2 (d₀ + 1)) ζ (Real.exp (A ^ C)) B

end

end LocalUniformity.DualSpec

import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.TailCriteria
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ResidueLimits

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace ArithmeticShiftLaws.AmplitudeProductSpec

open ResidueSpecs
noncomputable section

/-- Local sum through the exact valuation. -/
def localFactor (J : ℕ → ℂ) (p : Nat.Primes) (k : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (k + 1), J (p.val ^ j)

/-- The summand indexed by a positive integer, with its profinite divisibility mask. -/
def divisorTerm (J : ℕ → ℂ) (z : profiniteIntValue) (d : ℕ+) : ℂ :=
  if residueValue d.val z = 0 then J d.val else 0

/-- The divisor amplitude, using the usual totalized infinite sum. -/
def amplitude (J : ℕ → ℂ) (z : profiniteIntValue) : ℂ :=
  ∑' d : ℕ+, divisorTerm J z d

/-- The geometric probability that the local factor survives. -/
def localSurvival (J : ℕ → ℂ) (p : Nat.Primes) : ℝ :=
  (1 - (p.val : ℝ)⁻¹) *
    ∑' k : ℕ, if localFactor J p k ≠ 0 then ((p.val : ℝ) ^ k)⁻¹ else 0

abbrev localFactorType := type_of% @localFactor
abbrev divisorTermType := type_of% @divisorTerm
abbrev amplitudeType := type_of% @amplitude
abbrev localSurvivalType := type_of% @localSurvival

def primePowerSummableStatement : Prop :=
  ∀ J : ℕ → ℂ, TailCriteriaSpec.PrimeTailCriterion J →
    ∀ᵐ z ∂haarValue, Summable (fun p : Nat.Primes =>
      ∑ j ∈ Finset.Icc 1 (valuationValue p z), ‖J (p.val ^ j)‖)

def amplitudeProductStatement : Prop :=
  ∀ J : ℕ → ℂ, CoreSpec.IsMultiplicative J → TailCriteriaSpec.PrimeTailCriterion J →
    ∀ᵐ z ∂haarValue,
      Summable (fun d : ℕ+ => ‖divisorTerm J z d‖) ∧
      HasProd (fun p : Nat.Primes => localFactor J p (valuationValue p z)) (amplitude J z) ∧
      (amplitude J z ≠ 0 ↔ ∀ p : Nat.Primes, localFactor J p (valuationValue p z) ≠ 0)

def measurableAmplitudeStatement : Prop :=
  ∀ J : ℕ → ℂ, Measurable (amplitude J)

def survivalProbabilityStatement : Prop :=
  ∀ J : ℕ → ℂ, CoreSpec.IsMultiplicative J → TailCriteriaSpec.PrimeTailCriterion J →
    haarValue.real {z | amplitude J z ≠ 0} = ∏' p : Nat.Primes, localSurvival J p ∧
    0 < ∏' p : Nat.Primes, localSurvival J p

end
end ArithmeticShiftLaws.AmplitudeProductSpec

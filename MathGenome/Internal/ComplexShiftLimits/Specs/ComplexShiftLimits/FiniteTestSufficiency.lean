import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ComplexAsMask
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.FiniteCoset
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.LocalRatio

open MeasureTheory

namespace ComplexShiftLimits.FiniteTestSufficiencySpec

open AbstractMaskSpec ComplexAsMaskSpec CosetTestSpec LocalPairsSpec RadialSpec ResidueSpec
open ShiftSpec (Phase)

/-- With the common radial data and noise, a passing relative top phase gives
identical observed laws in the two models with those top phases frozen. -/
def frozenComparisonStatement : Prop :=
  ∀ (B : Set Nat.Primes) (a : RadialLogWeights B) (ℓ : ℝ) (r : ℕ+) (ρ : MaskNoise)
    (k : ℕ) (χ₁ χ₂ : ModelCharacter) (w₁ w₂ : Phase) (M₁ M₂ : ResidueMask),
    AdmissibleRadial B a →
    AdmissiblePhase w₁ → AdmissiblePhase w₂ →
    (∀ p ∈ B, w₁ p.val = 1 ∧ w₂ p.val = 1) →
    (∀ p ∉ B, localPhasePair χ₁ w₁ p = localPhasePair χ₂ w₂ p) →
    RepresentsRadialMask M₁ B a ℓ (localFactor χ₁ w₁) →
    RepresentsRadialMask M₂ B a ℓ (localFactor χ₂ w₂) →
    ∀ t₁ t₂ : Circle, t₂ / t₁ ∈ comparisonPhases B k χ₁ χ₂ w₁ w₂ →
      frozenMaskLaw M₁ r ρ k t₁ = frozenMaskLaw M₂ r ρ k t₂

/-- The relative coset and equality of the top power laws suffice for
equality of the full observed laws. -/
def comparisonMixtureStatement : Prop :=
  ∀ (B : Set Nat.Primes) (a : RadialLogWeights B) (ℓ : ℝ) (r : ℕ+) (ρ : MaskNoise)
    (k : ℕ) (χ₁ χ₂ : ModelCharacter) (w₁ w₂ : Phase) (M₁ M₂ : ResidueMask),
    AdmissibleRadial B a →
    AdmissiblePhase w₁ → AdmissiblePhase w₂ →
    (∀ p ∈ B, w₁ p.val = 1 ∧ w₂ p.val = 1) →
    (∀ p ∉ B, localPhasePair χ₁ w₁ p = localPhasePair χ₂ w₂ p) →
    RepresentsRadialMask M₁ B a ℓ (localFactor χ₁ w₁) →
    RepresentsRadialMask M₂ B a ℓ (localFactor χ₂ w₂) →
    ∀ (τ₁ τ₂ : ProbabilityMeasure Circle) (ξ : Circle),
      ξ ∈ comparisonPhases B k χ₁ χ₂ w₁ w₂ →
      let m := ambiguityOrder B k χ₁ w₁
      τ₂.map (fun t => t ^ m) = τ₁.map (fun t => ξ ^ m * t ^ m) →
      maskLaw M₁ r ρ k τ₁ = maskLaw M₂ r ρ k τ₂

end ComplexShiftLimits.FiniteTestSufficiencySpec

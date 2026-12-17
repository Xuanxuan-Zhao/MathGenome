import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Quotient

open MeasureTheory

namespace ComplexShiftLimits.MinimalPowerSpec

open ShiftSpec (Path shift Positive)
open RadialSpec ComplexModelSpec ComplexAsMaskSpec
open CosetTestSpec FiniteTestNecessitySpec PhaseModelSpec

/-- In a nonergodic model, exactly the positive multiples of the
self-comparison order can be read from the observed path. -/
def observablePowersStatement : Prop :=
  ∀ (B : Set Nat.Primes) (a : RadialLogWeights B) (ℓ : ℝ) (p : PhaseModelData),
    IsAdmissibleComplexModel (.nonzero B a ℓ p) →
    ¬ Ergodic (shift : Path ℂ → Path ℂ)
      (complexModelLaw (.nonzero B a ℓ p) : Measure (Path ℂ)) →
    ∀ χ w s ν, sourceData p = some (χ, w, s, ν) →
    ∀ r : Positive, r.val = phaseModelRootOrder p →
    ∀ n : ℕ, 0 < n →
    let μ := radialLiftJoint B a ℓ χ w r ν s
    ((∃ f : Path ℂ → Circle, Measurable f ∧
        (fun x => x.1 ^ n) =ᵐ[μ] (fun x => f x.2.2)) ↔
      ambiguityOrder B s.degree χ w ∣ n)

/-- An almost surely constant leading phase has all its powers observable. -/
def constantTopPowersStatement : Prop :=
  ∀ (B : Set Nat.Primes) (a : RadialLogWeights B) (ℓ : ℝ) (p : PhaseModelData),
    IsAdmissibleComplexModel (.nonzero B a ℓ p) →
    ∀ χ w s ν, sourceData p = some (χ, w, s, ν) →
    ∀ r : Positive, r.val = phaseModelRootOrder p →
    let μ := radialLiftJoint B a ℓ χ w r ν s
    ∀ c : Circle, (∀ᵐ x ∂μ, x.1 = c) →
    ∀ n : ℕ, 0 < n → ∃ f : Path ℂ → Circle, Measurable f ∧
      (fun x => x.1 ^ n) =ᵐ[μ] (fun x => f x.2.2)

end ComplexShiftLimits.MinimalPowerSpec

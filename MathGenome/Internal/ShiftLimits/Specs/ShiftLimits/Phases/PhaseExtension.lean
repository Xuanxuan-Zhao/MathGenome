import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Phases.Phase

open Filter
open scoped Topology

namespace ShiftLimits.PhaseExtensionSpec

def ofPrimeValuesApply : Prop :=
  ∀ (v : ℕ → Circle) (p : ℕ), p.Prime → Phase.ofPrimeValues v p = v p

def primeExtension : Prop :=
  ∀ v : ℕ → Circle, ∃! f : Phase, ∀ p : ℕ, p.Prime → f p = v p

def twistApply : Prop :=
  ∀ (t : ℝ) (n : ℕ), 0 < n →
    (Phase.twist t).toArithmeticSequence n = LocalUniformity.archimedeanTwist t n

def characterStarPrime : Prop :=
  ∀ (χ : LocalUniformity.ModelCharacter) (p : ℕ), p.Prime →
    (¬ p ∣ χ.character.conductor →
      (Phase.characterStar χ).toArithmeticSequence p =
        χ.character (p : ZMod (χ.level : ℕ))) ∧
    (p ∣ χ.character.conductor → Phase.characterStar χ p = 1)

def characterStarCoprime : Prop :=
  ∀ (χ : LocalUniformity.ModelCharacter) (n : ℕ), 0 < n →
    n.Coprime χ.character.conductor →
      (Phase.characterStar χ).toArithmeticSequence n =
        χ.character (n : ZMod (χ.level : ℕ))

def characterStarConductorOne : Prop :=
  ∀ χ : LocalUniformity.ModelCharacter, χ.character.conductor = 1 → Phase.characterStar χ = 1

def arithmeticSequenceProperties : Prop :=
  ∀ f : Phase, OrdinaryV89.CompletelyMultiplicative f.toArithmeticSequence ∧
    OrdinaryV89.OneBounded f.toArithmeticSequence ∧
    ∀ n : ℕ, 0 < n → ‖f.toArithmeticSequence n‖ = 1

def signedPowerProperties : Prop :=
  ∀ (f : Phase) (a : ℤ),
    OrdinaryV89.CompletelyMultiplicative (fun n ↦ f.toArithmeticSequence n ^ a) ∧
    OrdinaryV89.OneBounded (fun n ↦ f.toArithmeticSequence n ^ a) ∧
    ∀ n : ℕ, 0 < n →
      (f ^ a).toArithmeticSequence n = f.toArithmeticSequence n ^ a ∧
      ‖f.toArithmeticSequence n ^ a‖ = 1

def primeConvergenceAtPositive : Prop :=
  ∀ g : ℕ → Phase, Phase.PrimeConvergence g →
    ∀ n : ℕ, 0 < n → Tendsto (fun j ↦ g j n) atTop (𝓝 (1 : Circle))

end ShiftLimits.PhaseExtensionSpec

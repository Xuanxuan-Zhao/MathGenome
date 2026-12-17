import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Probe
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Prediction
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

open MeasureTheory
open scoped MeasureTheory

namespace ComplexShiftLimits.ConditionalStrengthSpec

noncomputable section

open ShiftSpec (Path ProcessLaw Positive)
open ResidueSpec RadialSpec PhaseModelSpec ComplexModelSpec ComplexAsMaskSpec
open EntropySpec (observedField)

def strictPast : Set ℤ := {i | i < 0}

def otherSites : Set ℤ := {i | i ≠ 0}

def observe {A : Type*} (x : Path (A × ℂ)) : Path ℂ := fun i => (x i).2

/-- Work on the completed joint sample space, conditioning only on observed sites. -/
def conditionalHarmonic {A : Type*} [MeasurableSpace A]
    (μ : ProcessLaw (A × ℂ)) (I : Set ℤ) (b : ℤ) :
    NullMeasurableSpace (Path (A × ℂ)) (μ : Measure _) → ℂ :=
  let P : Measure (Path (A × ℂ)) := μ
  P.completion[fun x => ProbeSpec.phaseHarmonic b (observe x 0) |
    @observedField (Path (A × ℂ)) ℂ MeasurableSpace.pi _ P observe I]

def conditionalNorm {A : Type*} [MeasurableSpace A]
    (μ : ProcessLaw (A × ℂ)) (I : Set ℤ) (b : ℤ) : ℝ :=
  ∫ x, ‖conditionalHarmonic μ I b x‖ ∂(μ : Measure (Path (A × ℂ))).completion

/-- Divisibility on naturals characterizes the gcd, with gcd zero for no positive indices. -/
def HasPositiveIndexGCD (s : ℤ → ℝ) (r : ℕ) : Prop :=
  ∀ d : ℕ, d ∣ r ↔ ∀ n : ℕ, 0 < n → 0 < s (n : ℤ) → d ∣ n

def rootedMagnitude (B : Set Nat.Primes) (r : Positive)
    (ρ : ProbabilityMeasure Circle) (b : ℤ) : ℝ :=
  if (r : ℤ) ∣ b then radialDensity B * ‖NoiseSpec.fourierMoment ρ (b / (r : ℤ))‖ else 0

open Classical in
def rootedValue (B : Set Nat.Primes) (χ : ModelCharacter) (w : ShiftSpec.Phase)
    (r : Positive) (ρ : ProbabilityMeasure Circle) (b : ℤ)
    (x : Path ((ProfiniteInt × Circle) × ℂ)) : ℂ :=
  if (x 0).1.1 ∈ radialLiveSet B ∧ (r : ℤ) ∣ b then
    ((localFactorPath χ w (x 0).1.1 0 * (x 0).1.2 : Circle) : ℂ) ^ (b / (r : ℤ)) *
      NoiseSpec.fourierMoment ρ (b / (r : ℤ))
  else 0

def HaarStrength : Prop :=
  ∀ B a ℓ, IsAdmissibleComplexModel (.nonzero B a ℓ .haar) →
    let μ := (radialHaarJointLaw B a ℓ).map MaskPredictionSpec.haarPath
    ∀ I ∈ ({strictPast, otherSites} : Set (Set ℤ)),
      (∀ b : ℤ, b ≠ 0 →
        (conditionalHarmonic μ I b =ᵐ[(μ : Measure (Path (ProfiniteInt × ℂ))).completion]
          fun _ => 0) ∧ conditionalNorm μ I b = 0) ∧
      HasPositiveIndexGCD (conditionalNorm μ I) 0

def RootedStrength (B : Set Nat.Primes) (a : RadialLogWeights B) (ℓ : ℝ)
    (r : Positive) (χ : ModelCharacter) (w : ShiftSpec.Phase)
    (ρ : ProbabilityMeasure Circle) (m : TopLawSpec.PhaseModel) : Prop :=
  ∃ μ : ProcessLaw ((ProfiniteInt × Circle) × ℂ),
    (μ : Measure _) =
      (radialLiftJoint B a ℓ χ w r ρ m).map (MaskPredictionSpec.rootedPath ∘ Prod.snd) ∧
    ∀ I ∈ ({strictPast, otherSites} : Set (Set ℤ)),
      (∀ b : ℤ, b ≠ 0 →
        (conditionalHarmonic μ I b =ᵐ[
          (μ : Measure (Path ((ProfiniteInt × Circle) × ℂ))).completion]
          rootedValue B χ w r ρ b) ∧ conditionalNorm μ I b = rootedMagnitude B r ρ b) ∧
      HasPositiveIndexGCD (conditionalNorm μ I) r

def FixedStrength : Prop :=
  ∀ B a ℓ r χ w t η, IsAdmissibleComplexModel (.nonzero B a ℓ (.fixed r χ w t η)) →
    RootedStrength B a ℓ r χ w fixedNoise (.fixed t η)

def MovingStrength : Prop :=
  ∀ B a ℓ r χ w d β ρ, IsAdmissibleComplexModel (.nonzero B a ℓ (.moving r χ w d β ρ)) →
    RootedStrength B a ℓ r χ w ρ (.moving d β)

end
end ComplexShiftLimits.ConditionalStrengthSpec

import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.SmallPrimeMoments
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.SmallPartMoments
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace ComplexShiftLimits.SmallFourierSpec

open NoiseDataSpec (JumpMeasure IsJumpLaw jumpExponent angleCentre)
open NoiseSpec (PartSize IsIntervalStepMark poissonDirichletOne fourierMoment)
open ShiftLimits.ListsSpec (LengthSequence)
open SmallPrimeMomentsSpec SmallPartMomentsSpec

noncomputable section

def empiricalFourier (N M : ShiftSpec.Positive) (g : ShiftSpec.Phase)
    (δ : ℝ) (b : ℤ) : ℂ :=
  (∑ n ∈ Finset.range (M : ℕ),
    Complex.exp (Complex.I * (b : ℂ) *
      ((∑ p ∈ smallPrimes N δ, primeAngle g p *
        ((if p ∣ n + 1 then 1 else 0) - (p : ℝ)⁻¹) : ℝ) : ℂ))) / (M : ℕ)

def smallPartFourier (K : PartSize → Circle) (δ s : ℝ) (b : ℤ) : ℂ :=
  ∫ a, Complex.exp (Complex.I * (b : ℂ) *
    ((smallSum K δ s a - angleCentre (smallIntensity K δ) : ℝ) : ℂ))
    ∂(poissonDirichletOne : Measure LengthSequence)

def primeSmallRangeLimits : Prop :=
  ∀ (N : ℕ → ShiftSpec.Positive) (g : ℕ → ShiftSpec.Phase)
    (δ : ℕ → ℝ) (B : JumpMeasure),
    Tendsto N atTop atTop →
    (∀ p : ℕ, p.Prime → Tendsto (fun j => g j p) atTop (𝓝 1)) →
    (∃ C : ℝ, ∀ j, ShiftSpec.delta (N j) (g j) 1 ≤ C) →
    Antitone δ → (∀ j, 0 < δ j) → Tendsto δ atTop (𝓝 0) →
    Tendsto (fun j => smallPrimeEnergy (N j) (g j) (δ j)) atTop (𝓝 B) →
    ∀ α : ℝ, 0 < α →
      (∀ k : ℕ, ∀ ε > (0 : ℝ), ∀ᶠ j in atTop, ∀ M : ShiftSpec.Positive,
        ((N j : ℕ) : ℝ) ^ α ≤ (M : ℕ) → M ≤ N j →
        ‖(empiricalMoment (N j) M (g j) (δ j) k : ℂ) -
          iteratedDeriv k (fun z => Complex.exp (jumpExponent B z)) 0‖ < ε) ∧
      (∀ (J : ProbabilityMeasure Circle), IsJumpLaw B J →
        ∀ b : ℤ, ∀ ε > (0 : ℝ), ∀ᶠ j in atTop, ∀ M : ShiftSpec.Positive,
          ((N j : ℕ) : ℝ) ^ α ≤ (M : ℕ) → M ≤ N j →
          ‖empiricalFourier (N j) M (g j) (δ j) b - fourierMoment J b‖ < ε)

def partSmallRangeLimits : Prop :=
  ∀ (K : ℕ → PartSize → Circle) (δ : ℕ → ℝ) (B : JumpMeasure),
    (∀ j, IsIntervalStepMark (K j)) →
    Antitone δ → (∀ j, 0 < δ j) → Tendsto δ atTop (𝓝 0) →
    Tendsto (fun j => smallEnergy (K j) (δ j)) atTop (𝓝 B) →
    ∀ α : ℝ, 0 < α →
      (∀ k : ℕ, ∀ ε > (0 : ℝ), ∀ᶠ j in atTop, ∀ s ∈ Icc α 1,
        ‖((∫ a, (smallSum (K j) (δ j) s a -
            angleCentre (smallIntensity (K j) (δ j))) ^ k
            ∂(poissonDirichletOne : Measure LengthSequence)) : ℂ) -
          iteratedDeriv k (fun z => Complex.exp (jumpExponent B z)) 0‖ < ε) ∧
      (∀ (J : ProbabilityMeasure Circle), IsJumpLaw B J →
        ∀ b : ℤ, ∀ ε > (0 : ℝ), ∀ᶠ j in atTop, ∀ s ∈ Icc α 1,
          ‖smallPartFourier (K j) (δ j) s b - fourierMoment J b‖ < ε)

end

end ComplexShiftLimits.SmallFourierSpec

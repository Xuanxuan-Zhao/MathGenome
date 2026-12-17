import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.JumpLaw
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.UniformSpace.UniformConvergence

open Filter MeasureTheory Set
open scoped BigOperators Topology NNReal

namespace ComplexShiftLimits.SmallPrimeMomentsSpec

noncomputable section

open NoiseDataSpec

def smallPrimes (N : ShiftSpec.Positive) (δ : ℝ) : Finset ℕ :=
  ((Finset.range ((N : ℕ) + 1)).filter Nat.Prime).filter
    (fun p => primePartSize N p ≤ δ)

def primeAngle (g : ShiftSpec.Phase) (p : ℕ) : ℝ :=
  (principalAngle (g p) : ℝ)

def empiricalMoment (N M : ShiftSpec.Positive) (g : ShiftSpec.Phase)
    (δ : ℝ) (k : ℕ) : ℝ :=
  (∑ n ∈ Finset.range (M : ℕ),
    (∑ p ∈ smallPrimes N δ, primeAngle g p *
      ((if p ∣ n + 1 then 1 else 0) - (p : ℝ)⁻¹)) ^ k) / (M : ℕ)

def bernoulliAverage {F : Type*} [Field F] (s : Finset ℕ) (f : (s → Bool) → F) : F :=
  ∑ b, (∏ p : s, if b p then (p.val : F)⁻¹ else 1 - (p.val : F)⁻¹) * f b

def independentSum (g : ShiftSpec.Phase) (s : Finset ℕ) (b : s → Bool) : ℝ :=
  ∑ p : s, primeAngle g p * ((if b p then 1 else 0) - (p.val : ℝ)⁻¹)

def independentMoment (N : ShiftSpec.Positive) (g : ShiftSpec.Phase)
    (δ : ℝ) (k : ℕ) : ℝ :=
  bernoulliAverage (smallPrimes N δ) (fun b => independentSum g (smallPrimes N δ) b ^ k)

def independentExponentialMoment (N : ShiftSpec.Positive) (g : ShiftSpec.Phase)
    (δ : ℝ) (z : ℂ) : ℂ :=
  bernoulliAverage (smallPrimes N δ)
    (fun b => Complex.exp (z * (independentSum g (smallPrimes N δ) b : ℂ)))

def bernoulliIncrement (g : ShiftSpec.Phase) (p : ℕ) (z : ℂ) : ℂ :=
  (Complex.exp (z * (primeAngle g p : ℂ)) - 1) / p

def independentLog (N : ShiftSpec.Positive) (g : ShiftSpec.Phase) (δ : ℝ) (z : ℂ) : ℂ :=
  ∑ p ∈ smallPrimes N δ,
    (Complex.log (1 + bernoulliIncrement g p z) - z * (primeAngle g p : ℂ) / p)

def smallPrimeEnergy (N : ShiftSpec.Positive) (g : ShiftSpec.Phase) (δ : ℝ) : JumpMeasure :=
  ∑ p ∈ smallPrimes N δ,
    Real.toNNReal (primeAngle g p ^ 2 / p) •
      JumpLawSpec.angleDirac (principalAngle (g p))

def momentComparison : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ (N M : ShiftSpec.Positive) (g : ShiftSpec.Phase) (δ α : ℝ),
      0 < α → ((N : ℕ) : ℝ) ^ α ≤ (M : ℕ) → M ≤ N →
      |empiricalMoment N M g δ k - independentMoment N g δ k| ≤
        C * ((N : ℕ) : ℝ) ^ ((k : ℝ) * δ) / (M : ℕ)

def independentMomentLimit : Prop :=
  ∀ (N : ℕ → ShiftSpec.Positive) (g : ℕ → ShiftSpec.Phase)
    (δ : ℕ → ℝ) (B : JumpMeasure),
    Tendsto N atTop atTop →
    (∀ p : ℕ, p.Prime → Tendsto (fun j => g j p) atTop (𝓝 1)) →
    (∃ C : ℝ, ∀ j, ShiftSpec.delta (N j) (g j) 1 ≤ C) →
    Antitone δ → (∀ j, 0 < δ j) → Tendsto δ atTop (𝓝 0) →
    Tendsto (fun j => smallPrimeEnergy (N j) (g j) (δ j)) atTop (𝓝 B) →
    ∀ R : ℝ, 0 ≤ R →
      let D := Metric.closedBall (0 : ℂ) R
      let L j := independentLog (N j) (g j) (δ j)
      let E j := independentExponentialMoment (N j) (g j) (δ j)
      (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j in atTop, ∀ z ∈ D,
        (∀ p ∈ smallPrimes (N j) (δ j), ‖bernoulliIncrement (g j) p z‖ ≤ 1 / 2) ∧
        Complex.exp (L j z) = E j z ∧
        ‖L j z - jumpExponent (smallPrimeEnergy (N j) (g j) (δ j)) z‖ ≤
          C * ∑ p ∈ smallPrimes (N j) (δ j), primeAngle (g j) p ^ 2 / (p : ℝ) ^ 2) ∧
      TendstoUniformlyOn L (jumpExponent B) atTop D ∧
      TendstoUniformlyOn E (fun z => Complex.exp (jumpExponent B z)) atTop D

end

end ComplexShiftLimits.SmallPrimeMomentsSpec

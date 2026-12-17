import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ProbeUpper
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ProbeLower

open Filter
open scoped Topology

namespace ComplexShiftLimits.StrengthSpec

open ShiftSpec ProbeSpec ConditionalStrengthSpec ComplexModelSpec ComplexNecessitySpec

noncomputable section

/-- The harmonic strength, with the point mass at one in the fixed branch. -/
def modelStrength (B : Set Nat.Primes) : PhaseModelSpec.PhaseModelData → ℤ → ℝ
  | .haar => fun _ => 0
  | .fixed r _ _ _ _ => rootedMagnitude B r ComplexAsMaskSpec.fixedNoise
  | .moving r _ _ _ _ ρ => rootedMagnitude B r ρ

/-- The outer variable enumerates the positive test orders as (J=k+1). -/
def lowerProbeProfile (b : ℤ) (f : Positive → ℂ) (N : ℕ → Positive) (k : ℕ) : ℝ :=
  liminf (fun j => harmonicProbe b k.succPNat f (N j)) atTop

def upperProbeProfile (b : ℤ) (f : Positive → ℂ) (N : ℕ → Positive) (k : ℕ) : ℝ :=
  limsup (fun j => harmonicProbe b k.succPNat f (N j)) atTop

def harmonicPredictionStrengthStatement : Prop :=
  ∀ (f : Positive → ℂ) (N : ℕ → Positive) (X : ProcessLaw ℂ),
    IsCompletelyMultiplicative f → IsOrdinaryShiftLimitAlong f N X →
    X ≠ zeroComplexLaw →
    let B := badPrimeSet f
    let a := goodPrimeLogs f
    ∃ ℓ phase, IsAdmissibleComplexModel (.nonzero B a ℓ phase) ∧
      X = complexModelLaw (.nonzero B a ℓ phase) ∧
      (∀ b : ℤ, b ≠ 0 →
        let s := modelStrength B phase b
        Tendsto (lowerProbeProfile b f N) atTop (𝓝 s) ∧
        Tendsto (upperProbeProfile b f N) atTop (𝓝 s) ∧
        ProbeUpperSpec.observedHarmonicNorm X strictPast b = s ∧
        ProbeUpperSpec.observedHarmonicNorm X otherSites b = s) ∧
      HasPositiveIndexGCD (fun b => liminf (lowerProbeProfile b f N) atTop)
        (PhaseModelSpec.phaseModelRootOrder phase)

/-- A completely multiplicative function whose phase tests stay maximal even
though its ordinary shift limit is the zero path. -/
def reciprocalZeroLimitStatement : Prop :=
  let f := fun n : Positive => ((n : ℕ) : ℂ)⁻¹
  IsCompletelyMultiplicative f ∧ IsFullShiftLimit (extend f) zeroComplexLaw ∧
    ∀ b : ℤ, b ≠ 0 →
      (∀ J N : Positive, harmonicProbe b J f N = 1) ∧
      ProbeUpperSpec.observedHarmonicNorm zeroComplexLaw strictPast b = 0 ∧
      ProbeUpperSpec.observedHarmonicNorm zeroComplexLaw otherSites b = 0

end
end ComplexShiftLimits.StrengthSpec

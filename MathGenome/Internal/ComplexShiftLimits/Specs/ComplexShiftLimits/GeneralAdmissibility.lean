import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.BadPrimes
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PowerCorrection

namespace ComplexShiftLimits.GeneralAdmissibilitySpec

open ShiftSpec PowerCorrectionSpec

/-- A nonzero finite ordinary shift limit forces the two radial summability
conditions for the canonical prime data of the fixed multiplicative function. -/
def generalAdmissibilityStatement : Prop :=
  ∀ (f : Positive → ℂ) (N : ℕ → Positive) (μ : ProcessLaw ℂ),
    IsMultiplicative f → IsOrdinaryShiftLimitAlong f N μ →
    μ ≠ BadPrimesSpec.zeroLaw →
    f 1 = 1 ∧
      Summable (fun p : badPrimes f => 1 / (p.val.val : ℝ)) ∧
      Summable (fun p : {p : Nat.Primes // p ∉ badPrimes f} =>
        min 1 (canonicalLogWeight f p.val ^ 2) / (p.val.val : ℝ))

end ComplexShiftLimits.GeneralAdmissibilitySpec

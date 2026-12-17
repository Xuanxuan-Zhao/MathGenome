import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Shift
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Complex.Basic

open MeasureTheory

namespace ComplexShiftLimits.ExtendZeroSpec

open ShiftSpec

/-- The zero-path limit of a fixed completely multiplicative function persists
at every fixed larger multiple of the cutoffs. -/
def extendZeroStatement : Prop :=
  ∀ (f : Positive → ℂ) (N : ℕ → Positive) (c : ℝ), 1 < c →
    IsCompletelyMultiplicative f →
    let zeroLaw : ProcessLaw ℂ := ⟨Measure.dirac (fun _ : ℤ => (0 : ℂ)), inferInstance⟩
    IsOrdinaryShiftLimitAlong f N zeroLaw →
      IsOrdinaryShiftLimitAlong f
        (fun j => (⌊c * ((N j : ℕ) : ℝ)⌋₊).toPNat') zeroLaw

end ComplexShiftLimits.ExtendZeroSpec

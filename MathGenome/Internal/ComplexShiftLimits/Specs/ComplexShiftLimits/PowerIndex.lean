import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Shift
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.Moments
import Mathlib.RingTheory.Int.Basic
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

namespace ComplexShiftLimits.PowerIndexSpec

/-- The signed, nonzero individual exponents in nonvanishing finite moments of a phase law. -/
def momentExponents (X : ShiftSpec.ProcessLaw Circle) : Set ℤ :=
  {b | b ≠ 0 ∧ ∃ (H : Finset ℤ) (a : ℤ → ℤ) (h : ℤ),
    h ∈ H ∧ a h = b ∧ ShiftLimits.MomentsSpec.processMoment X H a ≠ 0}

/-- The nonnegative generator of the integer ideal spanned by the occurring exponents. -/
noncomputable def powerIndex (X : ShiftSpec.ProcessLaw Circle) : ℕ :=
  (Submodule.IsPrincipal.generator (Ideal.span (momentExponents X))).natAbs

abbrev momentExponentsType := ShiftSpec.ProcessLaw Circle → Set ℤ
abbrev powerIndexType := ShiftSpec.ProcessLaw Circle → ℕ

def powerIndexGeneratesStatement : Prop :=
  ∀ X : ShiftSpec.ProcessLaw Circle,
    AddSubgroup.closure (momentExponents X) = AddSubgroup.zmultiples (powerIndex X : ℤ)

def dvdPowerIndexStatement : Prop :=
  ∀ (X : ShiftSpec.ProcessLaw Circle) (d : ℕ),
    d ∣ powerIndex X ↔ ∀ b ∈ momentExponents X, (d : ℤ) ∣ b

def powerIndexEqZeroStatement : Prop :=
  ∀ X : ShiftSpec.ProcessLaw Circle, powerIndex X = 0 ↔ momentExponents X = ∅

end ComplexShiftLimits.PowerIndexSpec

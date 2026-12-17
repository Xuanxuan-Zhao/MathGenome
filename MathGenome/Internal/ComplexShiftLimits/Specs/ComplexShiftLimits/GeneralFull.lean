import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Shift
import Mathlib.Dynamics.Ergodic.Ergodic

open MeasureTheory

namespace ComplexShiftLimits.GeneralFullSpec

open ShiftSpec

/-- Every full finite ordinary shift limit of a complex multiplicative function is ergodic. -/
def fullErgodicStatement : Prop :=
  ∀ (f : Positive → ℂ) (μ : ProcessLaw ℂ),
    IsMultiplicative f → IsFullShiftLimit (extend f) μ →
    Ergodic shift (μ : Measure (Path ℂ))

end ComplexShiftLimits.GeneralFullSpec

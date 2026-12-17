import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.MixedInverse
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PowerIndex
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace ComplexShiftLimits.MomentInverseSpec

open Companion.AnalyticDataSpec ShiftLimits.MomentsSpec

/-- Scalar input (I) of §5. Each nonzero site of a surviving moment admits
a primitive twist at every original cutoff. The height reflects only the
number of sites with nonzero exponent. -/
def momentInverseStatement : Prop :=
  ∀ (f : ShiftSpec.Phase) (N : ℕ → ℕ+) (X : ShiftSpec.ProcessLaw Circle),
    ShiftSpec.IsShiftLimitAlong (fun _ => f.circleExtend) N X →
    ∀ (H : Finset ℤ) (a : ℤ → ℤ), processMoment X H a ≠ 0 →
      ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, ∀ h ∈ H, a h ≠ 0 →
        ∃ (χ : ResidueSpec.ModelCharacter) (t : ℝ),
          (χ.character.conductor : ℝ) ≤ C ∧
          |t| ≤ (((N j : ℕ) : ℝ) ^ C) ∧
          |t| ≤ C * ((N j : ℕ) : ℝ) ^ max 2 (H.filter fun h => a h ≠ 0).card ∧
          ShiftSpec.delta (N j : ℕ) (f ^ a h) (twistPhase χ t) ≤ C

end ComplexShiftLimits.MomentInverseSpec

import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Residues
import Mathlib.Analysis.Asymptotics.Defs

open Filter

namespace ComplexShiftLimits.SharpSeparationSpec

/-- M14.1. A fixed primitive character at bounded squared prime distance
from polynomially bounded twists has conductor one, and the frequencies
are of order at most the reciprocal logarithm of the cutoff. -/
def sharpFrequencySeparationStatement : Prop :=
  ∀ (ψ : ResidueSpec.ModelCharacter) (M u : ℕ → ℝ) (C : ℝ),
    Tendsto M atTop atTop →
    (∀ j, |u j| ≤ (M j) ^ C) →
    (∀ j, ShiftSpec.delta ⌊M j⌋₊ (ShiftSpec.twist (u j)) (ResidueSpec.characterStar ψ) ≤ C) →
    ψ.character.conductor = 1 ∧
      Asymptotics.IsBigO atTop u (fun j => (Real.log (M j))⁻¹)

end ComplexShiftLimits.SharpSeparationSpec

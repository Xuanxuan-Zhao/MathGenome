import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Residues
import Mathlib.Data.Nat.Factorial.Basic

open Filter MeasureTheory

namespace ComplexShiftLimits.MaskProgressionSpec

open ResidueSpec

/-- All sites of a finite progression in a live set, including its initial site. -/
def progressionEvent (S : Set ProfiniteInt) (k d : ℕ) : Set ProfiniteInt :=
  {z | ∀ i : ℕ, i ≤ k → translate ((i * d : ℕ) : ℤ) z ∈ S}

def eventuallyFactorialStatement : Prop :=
  ∀ (S : Set ProfiniteInt) (k : ℕ), MeasurableSet S → 0 < residueHaar S →
    ∀ᶠ j : ℕ in atTop, 0 < residueHaar (progressionEvent S k j.factorial)

def existsPositiveStepStatement : Prop :=
  ∀ (S : Set ProfiniteInt) (k : ℕ), MeasurableSet S → 0 < residueHaar S →
    ∃ d : ℕ, 0 < d ∧ 0 < residueHaar (progressionEvent S k d)

end ComplexShiftLimits.MaskProgressionSpec

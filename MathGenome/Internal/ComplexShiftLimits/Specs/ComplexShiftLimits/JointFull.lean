import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.JointTests
import Mathlib.Dynamics.Ergodic.Ergodic

namespace ComplexShiftLimits.JointFullSpec

open ShiftSpec JointTestSpec MeasureTheory

/-- M19.4, with common-support scalar tests on precisely the retained coordinates. -/
def characterCriterionStatement : Prop :=
  ∀ {s : ℕ} (f : Fin s → Positive → ℂ),
    (∀ i, IsMultiplicative (f i)) → FullModulusWords f →
    (FullJointWords f ↔ FullMaskedCharacterWords f) ∧
    (FullMaskedCharacterWords f ↔ JointPrimeCharacterTests f) ∧
    (FullJointWords f ↔ JointPrimeCharacterTests f) ∧
    (∀ μ : ProcessLaw (Fin s → ℂ), IsFullShiftLimit (jointRow f) μ →
      Ergodic ShiftSpec.shift (μ : Measure (Path (Fin s → ℂ))))

/-- Coordinates whose modulus words tend to zero can be discarded for testing
joint convergence. -/
def discardZeroStatement : Prop :=
  ∀ {s : ℕ} (f : Fin s → Positive → ℂ),
    FullJointWords f ↔ FullJointWords (retainedTuple f)

/-- For completely multiplicative circle phases, test all integer character
products as ordinary complex-valued scalar words. -/
def phaseCriterionStatement : Prop :=
  ∀ {s : ℕ} (f : Fin s → Phase),
    FullJointWords (fun i n => (f i (n : ℕ) : ℂ)) ↔
      ∀ v : Fin s → ℤ, ∃ μ : ProcessLaw ℂ,
        IsFullShiftLimit (extend (fun n : Positive => ∏ i, (f i (n : ℕ) : ℂ) ^ v i)) μ

end ComplexShiftLimits.JointFullSpec

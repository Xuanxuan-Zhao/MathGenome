import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.HProgression
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Data.ZMod.Units

open Filter
open scoped Asymptotics

namespace ArithmeticShiftLaws.HFixedAP.Spec

/-- The prime number theorem for a fixed unit residue class, with a real cutoff. -/
def FixedProgression : Prop :=
  ∀ {Q : ℕ} [NeZero Q] (b : ZMod Q), IsUnit b →
    HProgression.Spec.progressionPsi b ~[atTop]
      (fun x : ℝ ↦ x / (Nat.totient Q : ℝ))

/-- The fixed-progression theorem for an integer representative of the class. -/
def FixedProgressionInt : Prop :=
  ∀ {Q : ℕ}, 1 ≤ Q → ∀ b : ℤ, IsCoprime b (Q : ℤ) →
    HProgression.Spec.progressionPsi (b : ZMod Q) ~[atTop]
      (fun x : ℝ ↦ x / (Nat.totient Q : ℝ))

end ArithmeticShiftLaws.HFixedAP.Spec

import MathGenome.Internal.Specs.D07.Ch10.IrreducibleNonprime

namespace Specs.NotesR057.D07.U156

open Specs.D07.Ch10.IrreducibleNonprime

/-- R057-D07-156. The specified pair has no greatest common divisor. -/
def NoGcd : Prop :=
  let w : R := Zsqrtd.sqrtd
  let x : R := 6
  let y : R := 2 * (1 + w)
  ¬ ∃ g : R, g ∣ x ∧ g ∣ y ∧ ∀ d : R, d ∣ x → d ∣ y → d ∣ g

end Specs.NotesR057.D07.U156

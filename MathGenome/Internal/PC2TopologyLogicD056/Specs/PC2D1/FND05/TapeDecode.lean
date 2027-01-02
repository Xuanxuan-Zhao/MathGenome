import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Tape
import Mathlib.Computability.Partrec

namespace PC2D1.FND05.TapeDecode
open Tape

abbrev Record := Nat × List Nat × Nat × List Nat

def record {m : Machine} (c : Config m) : Record :=
  (stateCode c.state, c.cells.left.map symbolCode, symbolCode c.cells.head,
    c.cells.right.map symbolCode)

namespace Spec
def simulation : Prop :=
  ∃ (start : Nat → Nat → Record) (advance : Nat → Record → Record)
      (scan : Record → Nat),
    Primrec₂ start ∧ Primrec₂ advance ∧ Primrec scan ∧
    (∀ m x, start (encode m) x = record (initial m x)) ∧
    (∀ m (c : Config m), advance (encode m) (record c) =
      record ((step m c).getD c)) ∧
    (∀ m (c : Config m), scan (record c) = output c.cells ∧
      scan (record c) ≤ c.cells.right.length + 1)

def translation : Prop :=
  ∃ compile : Nat → Nat, Computable compile ∧
    ∀ m x, Register.phi (compile (encode m)) x = eval m x

end Spec
end PC2D1.FND05.TapeDecode

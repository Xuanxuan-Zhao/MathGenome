import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.HypClass
import Mathlib.Topology.Perfect

namespace PC2D1.FND05.C05_08.Expected
open Lightface SequenceTrees C05_05

def perfectSubset : Prop := ∀ (z : Base) (A : Set Baire),
  Sigma11 z (C05_02.reals A) → (∃ x ∈ A, x ∉ HYP z) →
    ∃ K : Set Baire, K ⊆ A ∧ K.Nonempty ∧ Perfect K

def countable : Prop := ∀ (z : Base) (A : Set Baire),
  Sigma11 z (C05_02.reals A) → A.Countable → A ⊆ HYP z

def sections : Prop := ∀ (P : Baire → Baire → Prop),
  Sigma11 (m := 0) (r := 2) none (fun _ x => P (x 0) (x 1)) →
    ∀ z : Baire, {x | P z x}.Countable → ∀ x, P z x → x ∈ HYP (some (graph z))

end PC2D1.FND05.C05_08.Expected

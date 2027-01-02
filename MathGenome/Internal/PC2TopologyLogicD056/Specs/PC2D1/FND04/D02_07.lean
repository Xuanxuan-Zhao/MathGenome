import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.TreeWqo
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.BadDescent

namespace PC2D1.FND04.D02_07
open BinaryTrees TreeCodes PABase FiniteRecords TwoSort

/-- No set is the graph of a total single-valued bad sequence.
The graph uses set name 1 and the pair coding of C03-01. -/
def assertion (d e : F) : Sentence := close (BadDescent.bad d e).neg

/-- The comparison and the unprovability statement use the same tests. -/
def expected : Prop :=
  TreeWqo.Spec.tree_wqo ∧
  ∃ (a c g d e h k : F) (D : Nat → Nat) (E : Nat → Nat → Nat),
    unary a (fun x => (Cantor.valid x).toNat) ∧
    binary c (fun x y => (Cantor.less x y).toNat) ∧
    binary g Records.read ∧
    Primrec D ∧ Primrec₂ E ∧ unary d D ∧ binary e E ∧
    (∀ x, D x = 1 ↔ ∃ s, TreeCodes.code s = x) ∧
    (∀ x y, E x y = 1 ↔ ∃ s t, TreeCodes.code s = x ∧ TreeCodes.code t = y ∧ Embeds s t) ∧
    Rules g c a d e h k ∧ ¬ Proves ACA (assertion d e)
end PC2D1.FND04.D02_07

import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.JumpHierarchy
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.BorelSyntax

namespace PC2D1.FND05.HierarchyEvaluator
open Lightface BorelSyntax JumpHierarchy Oracle FND04.PairData StringCodes

def integerInput (n : ℕ) : SequenceTrees.Baire :=
  interleave (m := 1) (r := 0) (fun _ => n) Fin.elim0

def Expected.evaluation : Prop :=
  ∀ (z : Base) (C : Code z),
    ∃ p : ℕ → ℕ → ℕ, Primrec₂ p ∧
    ∀ H, Hierarchy z (KBOrder.kbCode (code '' C.val.tree.val)) H →
      (∀ n, ∃ A, Assignment C.val (integerInput n) A ∧
        ∀ s ∈ C.val.tree.val, characteristic (code '' A) (code s) ∈
          phi (p (code s) n) {i | pairT (code s) i ∈ H} 0) ∧
      turingLE {n | integerInput n ∈ denotes C} (fullJoin z H)
end PC2D1.FND05.HierarchyEvaluator

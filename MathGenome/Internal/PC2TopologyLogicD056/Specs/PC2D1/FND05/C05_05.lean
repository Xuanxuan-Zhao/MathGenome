import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.HierarchyEvaluator

namespace PC2D1.FND05.C05_05
open Lightface JumpHierarchy Oracle SequenceTrees

def HYP (z : Base) : Set Baire :=
  {x | Delta11 (m := 1) (r := 0) z (fun a _ => a 0 ∈ graph x)}

namespace Expected
def HYPType := Base → Set Baire

def integerSets : Prop := ∀ z (A : Set ℕ),
  Delta11 (m := 1) (r := 0) z (fun a _ => a 0 ∈ A) ↔
    ∃ c ∈ KBOrder.WO, turingLE (KBOrder.name c) (oracle z) ∧
      ∃ H, Hierarchy z c H ∧ turingLE A (fullJoin z H)

def conversions : Prop :=
  ∃ f g : ℕ → ℕ, Primrec f ∧ Primrec g ∧
    ∀ e X (x : Baire),
      (computes e X x → computes (f e) X (characteristic (graph x))) ∧
      (computes e X (characteristic (graph x)) → computes (g e) X x)

def reals : Prop := ∀ z (x : Baire), x ∈ HYP z ↔
  ∃ c ∈ KBOrder.WO, turingLE (KBOrder.name c) (oracle z) ∧
    ∃ H, Hierarchy z c H ∧ functionReducible x (fullJoin z H)
end Expected
end PC2D1.FND05.C05_05

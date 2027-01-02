import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.BorelSyntax

namespace PC2D1.FND05.BorelTruth
open SequenceTrees Lightface BorelSyntax

def nodes (y : Baire) : Set (Word ℕ) := {s | y (StringCodes.code s) = 1}

def correct (C : SyntaxTree) : Relation 0 2 :=
  fun _ x => Assignment C (x 1) (nodes (x 0))

namespace Expected

def unique : Prop := ∀ {z : Base} (C : Code z) (x : Baire),
  ∃! A, Assignment C.val x A

def empty : Prop := ∀ {z : Base} (C : Code z) (x : Baire) A,
  Assignment C.val x A → ∀ s ∈ C.val.tree.val,
  (∀ i : ℕ, s ++ [i] ∉ C.val.tree.val) →
  (C.val.label s = .union → s ∉ A) ∧ (C.val.label s = .inter → s ∈ A)

def arithmetic : Prop := ∀ {z : Base} (C : Code z), Arithmetic z (correct C.val)

def roots : Prop := ∀ {z : Base} (C : Code z) (x : Baire),
  (x ∈ denotes C ↔ ∃ y, Assignment C.val x (nodes y) ∧ [] ∈ nodes y) ∧
  (x ∉ denotes C ↔ ∃ y, Assignment C.val x (nodes y) ∧ [] ∉ nodes y)

def delta : Prop := ∀ {z : Base} (C : Code z),
  Delta11 (m := 0) (r := 1) z (fun _ x => x 0 ∈ denotes C)

end Expected
end PC2D1.FND05.BorelTruth

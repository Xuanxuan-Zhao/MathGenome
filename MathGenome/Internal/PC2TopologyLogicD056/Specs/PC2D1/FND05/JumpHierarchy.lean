import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.KBOrder

namespace PC2D1.FND05.JumpHierarchy
open Lightface KBOrder Oracle FND04.PairData SequenceTrees
noncomputable section

def withBase : Base → Set ℕ → Set ℕ
  | none, A => A
  | some Z, A => join Z A

def earlier (z : Base) (c : Code) (H : Set ℕ) (a : ℕ) : Set ℕ :=
  withBase z {q | c.rel (fstT q) a ∧ q ∈ H}

def fullJoin (z : Base) (H : Set ℕ) := withBase z H

/-- H is the raw column code, with all positions outside the field zero. -/
def Hierarchy (z : Base) (c : Code) (H : Set ℕ) : Prop :=
  ∀ a i, pairT a i ∈ H ↔ a ∈ c.dom ∧ i ∈ jump (earlier z c H a)

def readSet (y : Baire) : Set ℕ := {q | y q = 1}

namespace Expected
def withBaseType := Base → Set ℕ → Set ℕ
def earlierType := Base → Code → Set ℕ → ℕ → Set ℕ
def fullJoinType := Base → Set ℕ → Set ℕ
def HierarchyType := Base → Code → Set ℕ → Prop
def readSetType := Baire → Set ℕ
def unique : Prop := ∀ z c, c ∈ WO → ∃! H, Hierarchy z c H
def arithmetic : Prop := ∀ z c, turingLE (name c) (oracle z) →
  Arithmetic (m := 0) (r := 1) z (fun _ x => Hierarchy z c (readSet (x 0)))
def delta : Prop := ∀ z c, c ∈ WO → turingLE (name c) (oracle z) →
  ∀ H, Hierarchy z c H → ∀ A, turingLE A (fullJoin z H) →
    Delta11 (m := 1) (r := 0) z (fun a _ => a 0 ∈ A)
end Expected
end
end PC2D1.FND05.JumpHierarchy

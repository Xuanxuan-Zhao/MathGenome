import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Lightface

namespace PC2D1.FND05.BorelSyntax
open SequenceTrees Lightface
noncomputable section

inductive Label where
  | union
  | inter
  | test (u : Word ℕ)
  | avoid (u : Word ℕ)
  | yes
  | no

def dual : Label → Label
  | .union => .inter
  | .inter => .union
  | .test u => .avoid u
  | .avoid u => .test u
  | .yes => .no
  | .no => .yes

/-- One global bit selects which member of each dual pair has even code. -/
def encode (flip : Bool) : Label → ℕ
  | .union => flip.toNat
  | .inter => (!flip).toNat
  | .yes => 2 + flip.toNat
  | .no => 2 + (!flip).toNat
  | .test u => 4 + 2 * StringCodes.code u + flip.toNat
  | .avoid u => 4 + 2 * StringCodes.code u + (!flip).toNat

structure SyntaxTree where
  tree : SequenceTrees.Tree ℕ
  label : Word ℕ → Label

def operation : Label → Prop
  | .union | .inter => True
  | _ => False

/-- No requirements on labels off the tree. The same program and coding
convention must work at every node. -/
def LabelsRecursive (z : Base) (C : SyntaxTree) : Prop :=
  ∃ (flip : Bool) (e : ℕ), ∀ s ∈ C.tree.val,
    encode flip (C.label s) ∈ Oracle.phi e (oracle z) (StringCodes.code s)

def Valid (z : Base) (C : SyntaxTree) : Prop :=
  [] ∈ C.tree.val ∧ WellFoundedTree C.tree ∧ RecursiveTree z C.tree ∧
  LabelsRecursive z C ∧ ∀ s i, s ++ [i] ∈ C.tree.val → operation (C.label s)

abbrev Code (z : Base) := {C : SyntaxTree // Valid z C}

def complement (C : SyntaxTree) : SyntaxTree :=
  ⟨C.tree, fun s => dual (C.label s)⟩

def rule (T : SequenceTrees.Tree ℕ) (x : Baire) (A : Set (Word ℕ)) (s : Word ℕ) :
    Label → Prop
  | .union => ∃ i : ℕ, s ++ [i] ∈ T.val ∧ s ++ [i] ∈ A
  | .inter => ∀ i : ℕ, s ++ [i] ∈ T.val → s ++ [i] ∈ A
  | .test u => x ∈ cylinder u
  | .avoid u => x ∉ cylinder u
  | .yes => True
  | .no => False

/-- A records precisely the true nodes, with no extraneous entries. -/
def Assignment (C : SyntaxTree) (x : Baire) (A : Set (Word ℕ)) : Prop :=
  A ⊆ C.tree.val ∧ ∀ s ∈ C.tree.val, s ∈ A ↔ rule C.tree x A s (C.label s)

def denotes {z : Base} (C : Code z) : Set Baire :=
  {x | ∃ A, Assignment C.val x A ∧ [] ∈ A}

namespace Expected
def LabelValue := Label
def SyntaxTreeValue := SyntaxTree
def LabelType := Type
def dualType := Label → Label
def encodeType := Bool → Label → ℕ
def SyntaxTreeType := Type
def operationType := Label → Prop
def LabelsRecursiveType := Base → SyntaxTree → Prop
def ValidType := Base → SyntaxTree → Prop
def CodeType := Base → Type
def complementType := SyntaxTree → SyntaxTree
def ruleType := SequenceTrees.Tree ℕ → Baire → Set (Word ℕ) → Word ℕ → Label → Prop
def AssignmentType := SyntaxTree → Baire → Set (Word ℕ) → Prop
def denotesType := {z : Base} → Code z → Set Baire

def validComplement : Prop := ∀ {z C}, Valid z C → Valid z (complement C)
def dualAssignment : Prop := ∀ {C x A}, Assignment C x A →
  Assignment (complement C) x (C.tree.val \ A)
def emptyOps : Prop := ∀ (T : SequenceTrees.Tree ℕ) x A s,
  (∀ i : ℕ, s ++ [i] ∉ T.val) → ¬ rule T x A s .union ∧ rule T x A s .inter
end Expected
end
end PC2D1.FND05.BorelSyntax

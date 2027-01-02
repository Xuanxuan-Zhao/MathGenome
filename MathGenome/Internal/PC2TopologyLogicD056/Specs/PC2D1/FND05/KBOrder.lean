import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Lightface
import Mathlib.SetTheory.Ordinal.Family
import Mathlib.Order.WellFounded

namespace PC2D1.FND05.KBOrder
open SequenceTrees Lightface StringCodes FND04.PairData
noncomputable section

structure Code where
  dom : Set ℕ
  rel : ℕ → ℕ → Prop

def name (c : Code) : Set ℕ := {q |
  if fstT q = 0 then sndT q ∈ c.dom else c.rel (fstT q - 1) (sndT q)}

/-- Row zero codes the field. Row i+1 codes comparisons with left argument i. -/
def ofName (X : Set ℕ) : Code :=
  ⟨{i | pairT 0 i ∈ X}, fun i j => pairT (i+1) j ∈ X⟩


def onField (c : Code) (i j : c.dom) := c.rel i j
def supported (c : Code) := ∀ i j, c.rel i j → i ∈ c.dom ∧ j ∈ c.dom
def linear (c : Code) := supported c ∧ IsStrictTotalOrder c.dom (onField c)
def WO : Set Code := {c | supported c ∧ IsWellOrder c.dom (onField c)}
def woNames : Set (Set ℕ) := {X | ofName X ∈ WO}
def orderType (c : Code) (h : c ∈ WO) : Ordinal.{0} :=
  @Ordinal.type _ (onField c) h.2

def recursiveTypes (z : Base) : Set Ordinal.{0} :=
  {a | ∃ c : Code, ∃ h : c ∈ WO, Oracle.turingLE (name c) (oracle z) ∧ orderType c h = a}
def omegaOne (z : Base) := sSup (recursiveTypes z)
def churchKleene := omegaOne none

def descendant (T : SequenceTrees.Tree ℕ) (s t : T.val) :=
  List.IsPrefix t.val s.val ∧ t.val.length < s.val.length

/-- The end marker exceeds every digit. -/
def kb (s t : List ℕ) : Prop :=
  ∃ i < s.length, s.take i = t.take i ∧
    (i = t.length ∨ (i < t.length ∧ s.getD i 0 < t.getD i 0))

def kbCode (A : Set ℕ) : Code :=
  ⟨A, fun i j => i ∈ A ∧ j ∈ A ∧ kb (decode i) (decode j)⟩

def complete (c : Code) : Code :=
  ⟨Set.univ, fun i j => c.rel i j ∨ (j ∉ c.dom ∧ (i ∈ c.dom ∨ i < j))⟩

namespace Expected
def nameType := Code → Set ℕ
def ofNameType := Set ℕ → Code
def woNamesType := Set (Set ℕ)
def WOType := Set Code
def orderTypeType := (c : Code) → c ∈ WO → Ordinal.{0}
def recursiveTypesType := Base → Set Ordinal.{0}
def omegaOneType := Base → Ordinal.{0}
def churchKleeneType := Ordinal.{0}
def descendantType := (T : SequenceTrees.Tree ℕ) → T.val → T.val → Prop
def kbType := List ℕ → List ℕ → Prop
def kbCodeType := Set ℕ → Code
def completeType := Code → Code

def coding : Prop := Function.LeftInverse ofName name ∧ Function.RightInverse ofName name ∧
  ∀ c, name c ∈ woNames ↔ c ∈ WO
def pathOfNoTerminal : Prop := ∀ (T : SequenceTrees.Tree ℕ) (S : Set T.val), S.Nonempty →
  (∀ a ∈ S, ∃ b ∈ S, descendant T b a) → ∃ x, x ∈ body T
def bits : Prop := ∀ c i j, (pairT 0 i ∈ name c ↔ i ∈ c.dom) ∧
  (pairT (i+1) j ∈ name c ↔ c.rel i j)
def descent : Prop := ∀ c, c ∈ WO ↔ linear c ∧ ¬ ∃ f : ℕ → ℕ, ∀ n, c.rel (f (n+1)) (f n)
def recursion : Prop := ∀ T : SequenceTrees.Tree ℕ, WellFoundedTree T ↔ WellFounded (descendant T)
def comparison : Prop := ∀ A, linear (kbCode A)
def detection : Prop := ∀ T : SequenceTrees.Tree ℕ, kbCode (code '' T.val) ∈ WO ↔ WellFoundedTree T
def extension : Prop := ∀ c, linear c → (complete c).dom = Set.univ ∧
  linear (complete c) ∧ (complete c ∈ WO ↔ c ∈ WO)
def effective : Prop :=
  (∃ e, ∀ A, Oracle.computes e A (Oracle.characteristic (name (kbCode A)))) ∧
  (∃ e, ∀ c, Oracle.computes e (name c) (Oracle.characteristic (name (complete c))))
def initialSegment : Prop := ∀ z, (∀ a ∈ recursiveTypes z, ∀ b < a, b ∈ recursiveTypes z) ∧
  (∀ a ∈ recursiveTypes z, ∃ b ∈ recursiveTypes z, a < b)
def bound : Prop := ∀ z, recursiveTypes z = Set.Iio (omegaOne z) ∧
  (Set.Iio (omegaOne z)).Countable
end Expected
end
end PC2D1.FND05.KBOrder

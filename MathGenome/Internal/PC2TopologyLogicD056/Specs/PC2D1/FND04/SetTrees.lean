import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.SetFamilies
import Mathlib.Logic.Small.List
import Mathlib.SetTheory.ZFC.Ordinal

universe u
namespace PC2D1.FND04.SetTrees
open SetFamilies
noncomputable section
variable {A : ZFSet.{u}} (B : Family A)

abbrev Word := List ↥(extend B)
abbrev Graph := Word B → ↥A → Prop

variable {B}
def Node (t : Graph B) (w : Word B) := ∃ a, t w a

/-- Non-nodes are isolated when the edge condition holds. -/
def Child (t : Graph B) (v w : Word B) :=
  ∃ e, v = w ++ [e] ∧ Node t v

structure Valid (t : Graph B) : Prop where
  root : Node t []
  single : ∀ w a c, t w a → t w c → a = c
  edges : ∀ w e, Node t (w ++ [e]) ↔ ∃ a, t w a ∧ ∃ b, e = tag B a b
  wf : WellFounded (Child t)

variable (B)
abbrev Tree := {t : Graph B // Valid t}
abbrev Polynomial (X : Type (u+1)) := Σ a : A, (↥(B a) → X)

def wordCode (w : Word B) : ZFSet.{u} :=
  ZFSet.range fun i : Fin w.length =>
    ZFSet.pair (i.val : Ordinal.{u}).toZFSet (w.get i).val

def code (t : Tree B) : ZFSet.{u} :=
  ZFSet.range fun p : {p : Word B × ↥A // t.val p.1 p.2} =>
    ZFSet.pair (wordCode B p.val.1) p.val.2.val

def W : ZFSet.{u} := ZFSet.range (code B)

def encode (t : Tree B) : W B := ⟨code B t, ZFSet.mem_range_self t⟩

def Grafts (p : Polynomial B (Tree B)) (t : Tree B) : Prop :=
  t.val [] p.1 ∧ ∀ b w a, t.val (tag B p.1 b :: w) a ↔ (p.2 b).val w a

def Subtree (s t : Tree B) : Prop :=
  ∃ (a : A) (_ : t.val [] a) (b : B a), ∀ w c, s.val w c ↔ t.val (tag B a b :: w) c

namespace Expected
def coding : Prop := ∀ {A : ZFSet.{u}} (B : Family A),
  Function.Injective (wordCode B) ∧ Function.Bijective (encode B) ∧
  ∀ (t : Tree B) w (a : A), ZFSet.pair (wordCode B w) a.val ∈ code B t ↔ t.val w a
def trees : Prop := ∀ {A : ZFSet.{u}} (B : Family A),
  (∃ sup : Polynomial B (Tree B) ≃ Tree B, ∀ p, Grafts B p (sup p)) ∧
  WellFounded (Subtree B) ∧
  ((∀ a, Nonempty ↥(B a)) → W B = ∅) ∧
  ∀ (t : Tree B) (v w : Word B), Node t.val (v ++ w) → Node t.val v
end Expected
end
end PC2D1.FND04.SetTrees

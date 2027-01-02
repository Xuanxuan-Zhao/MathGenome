import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C02_01
import Mathlib.Logic.Equiv.List
import Mathlib.Order.PiLex

namespace PC2D1.FND06.TreeOrder
open PC2D1.FND05.SequenceTrees PC2D1.FND06.Analytic
open scoped Classical
noncomputable section

scoped instance boolPolish : PolishSpace Bool :=
  (continuous_of_discreteTopology (f := Bool.toNat) |>.isClosedEmbedding
    (by intro a b h; cases a <;> cases b <;> simp_all)).polishSpace

abbrev Cube := List ℕ → Bool
def nodes (T : Cube) : Set (List ℕ) := {s | T s = true}
def trees : Set Cube := {T | IsTree (nodes T)}
abbrev Tr := ↥trees
def asTree (T : Tr) : FND05.SequenceTrees.Tree ℕ := ⟨nodes T.val, T.property⟩
def WF : Set Tr := {T | ¬ (body (asTree T)).Nonempty}

abbrev Code := (ℕ × ℕ) → Bool
def rel (r : Code) (i j : ℕ) : Prop := r (i,j) = true
def linear (r : Code) : Prop :=
  (∀ i, ¬ rel r i i) ∧
  (∀ i j k, rel r i j → rel r j k → rel r i k) ∧
  (∀ i j, i = j ∨ rel r i j ∨ rel r j i)
def WO : Set Code := {r | linear r ∧ WellFounded (rel r)}

def enumWord : ℕ ≃ List ℕ := (Denumerable.eqv (List ℕ)).symm
/-- Missing digits are top, putting every extension before its proper prefixes. -/
def digit (s : List ℕ) (n : ℕ) : WithTop ℕ := s[n]?
def kb (s t : List ℕ) : Prop := toLex (digit s) < toLex (digit t)
def code (T : Tr) : Code := fun (i,j) =>
  if T.val (enumWord i) then
    if T.val (enumWord j) then decide (kb (enumWord i) (enumWord j)) else true
  else if T.val (enumWord j) then false else decide (i < j)

namespace Expected
def trees_closed : Prop := IsClosed trees
def code_continuous : Prop := Continuous code
def code_linear : Prop := ∀ T, linear (code T)
def code_wo : Prop := ∀ T, code T ∈ WO ↔ T ∈ WF
def linear_borel : Prop := MeasurableSet {r : Code | linear r}
def wo_coanalytic : Prop := coanalytic WO
end Expected
end
end PC2D1.FND06.TreeOrder

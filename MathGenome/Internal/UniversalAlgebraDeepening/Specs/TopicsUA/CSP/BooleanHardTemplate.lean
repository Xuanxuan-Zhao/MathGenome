import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.ThreeCNF
import Mathlib.Data.Fintype.Basic

namespace TopicsUA.CSP.BooleanHardTemplate

open TimeModelSpec (Word SymbolEnumeration cspLanguage encodeInstance)
open ThreeCNF (Formula Literal Clause)

inductive Symbol where
  | E
  | Q
  deriving DecidableEq

instance : Fintype Symbol :=
  Fintype.ofList [.E, .Q] (by intro s; cases s <;> simp)

abbrev signature : Signature where
  Symbol := Symbol
  arity
    | .E => 2
    | .Q => 3
  fintypeSymbol := inferInstance

/-- The argument tuples for disequality and integral sum one. -/
def template : Template signature where
  Carrier := Bool
  Rel
    | .E => {x | x (0 : Fin 2) ≠ x (1 : Fin 2)}
    | .Q => {x | (x (0 : Fin 3)).toNat + (x (1 : Fin 3)).toNat + (x (2 : Fin 3)).toNat = 1}
  fintypeCarrier := inferInstance
  nonemptyCarrier := inferInstance

def enumeration : SymbolEnumeration signature where
  toFun
    | .E => ⟨0, by decide⟩
    | .Q => ⟨1, by decide⟩
  invFun i := if i.val = 0 then .E else .Q
  left_inv := by intro s; cases s <;> rfl
  right_inv := by
    intro i
    have hi : i.val < 2 := i.isLt
    apply Fin.ext
    dsimp only
    by_cases h : i.val = 0
    · rw [ite_eq_left h]
      exact h.symm
    · rw [ite_eq_right h]
      exact (show ∀ k : Nat, k < 2 → k ≠ 0 → 1 = k by omega) i.val hi h

abbrev language := cspLanguage enumeration template

/-- Complementary pairs precede the six fresh variables of each clause. -/
def variableCount (F : Formula) : Nat := 2 * F.numVars + 6 * F.clauses.length

def literalVar (F : Formula) (l : Literal F.numVars) : Fin (variableCount F) :=
  ⟨2 * l.var.val + (if l.positive then 0 else 1), by
    have h := l.var.isLt
    unfold variableCount
    split <;> omega⟩

def opposite {n : Nat} (l : Literal n) : Literal n := ⟨l.var, !l.positive⟩

def selector (F : Formula) (j : Fin F.clauses.length) (i : Fin 3) :
    Fin (variableCount F) :=
  ⟨2 * F.numVars + 6 * j.val + i.val, by
    have := j.isLt
    have := i.isLt
    unfold variableCount
    omega⟩

def slack (F : Formula) (j : Fin F.clauses.length) (i : Fin 3) :
    Fin (variableCount F) :=
  ⟨2 * F.numVars + 6 * j.val + 3 + i.val, by
    have := j.isLt
    have := i.isLt
    unfold variableCount
    omega⟩

def clauseLiteral {n : Nat} (c : Clause n) : Fin 3 → Literal n :=
  ![c.first, c.second, c.third]

def complementConstraint (F : Formula) (i : Fin F.numVars) :
    Constraint signature (variableCount F) :=
  ⟨.E, ![literalVar F ⟨i, true⟩, literalVar F ⟨i, false⟩]⟩

def selectorConstraint (F : Formula) (j : Fin F.clauses.length) :
    Constraint signature (variableCount F) :=
  ⟨.Q, selector F j⟩

def slackConstraint (F : Formula) (j : Fin F.clauses.length) (i : Fin 3) :
    Constraint signature (variableCount F) :=
  let l := clauseLiteral F.clauses[j] i
  ⟨.Q, ![selector F j i, literalVar F (opposite l), slack F j i]⟩

def clauseConstraints (F : Formula) (j : Fin F.clauses.length) :
    List (Constraint signature (variableCount F)) :=
  [selectorConstraint F j, slackConstraint F j 0, slackConstraint F j 1, slackConstraint F j 2]

/-- Each clause occurrence gets its own selectors and slack variables. -/
def ofFormula (F : Formula) : Instance signature where
  numVars := variableCount F
  constraints := List.ofFn (complementConstraint F) ++
    (List.ofFn (clauseConstraints F)).flatten

def cnfToCsp (w : Word) : Word :=
  match ThreeCNF.decodeFormula w with
  | none => []
  | some F => encodeInstance enumeration (ofFormula F)

end TopicsUA.CSP.BooleanHardTemplate

namespace TopicsUA.CSP.BooleanHardTemplateSpec

open BooleanHardTemplate
open TimeModelSpec (polyTime manyOneReduction npComplete)

def GadgetSize : Prop :=
  ∀ F : ThreeCNF.Formula, (ofFormula F).numVars = 2 * F.numVars + 6 * F.clauses.length ∧
    (ofFormula F).constraints.length = F.numVars + 4 * F.clauses.length

def GadgetCorrect : Prop :=
  ∀ F : ThreeCNF.Formula, ThreeCNF.Satisfiable F ↔ Specs.satisfiable (ofFormula F) template

def CNFToCspCorrect : Prop :=
  ∀ w, ThreeCNF.language w ↔ language (cnfToCsp w)

def CNFToCspTime : Prop := polyTime id id cnfToCsp

def CNFReduction : Prop := manyOneReduction ThreeCNF.language language

def NPComplete : Prop := npComplete language

end TopicsUA.CSP.BooleanHardTemplateSpec

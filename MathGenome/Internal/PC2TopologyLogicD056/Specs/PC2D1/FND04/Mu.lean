import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Modal
import Mathlib.Data.Finset.Lattice.Fold

namespace PC2D1.FND04.Mu

universe u

/-- Set names and propositional atoms occupy distinct syntactic positions. -/
abbrev Var := ℕ

inductive Formula where
  | atom (p : Modal.Atom)
  | negAtom (p : Modal.Atom)
  | bot
  | top
  | var (x : Var)
  | conj (A B : Formula)
  | disj (A B : Formula)
  | box (A : Formula)
  | dia (A : Formula)
  | mu (x : Var) (body : Formula)
  | nu (x : Var) (body : Formula)
  deriving DecidableEq

namespace Formula

def fv : Formula → Finset Var
  | atom _ | negAtom _ | bot | top => ∅
  | var x => {x}
  | conj A B | disj A B => A.fv ∪ B.fv
  | box A | dia A => A.fv
  | mu x A | nu x A => A.fv.erase x

def Closed (A : Formula) : Prop := A.fv = ∅

/-- Avoid every free name in an image that can be inserted in the body.
Only the finite restriction of the assignment to the body is inspected. -/
def fresh (A : Formula) (σ : Var → Formula) : Var :=
  (A.fv.sup fun z => (σ z).fv.sup id) + 1

/-- Simultaneous substitution on named representatives. At each binder,
redirect occurrences of its variable to the new name, overriding any
earlier assignment. Inserted formulas are returned intact at leaves. -/
def substMany : Formula → (Var → Formula) → Formula
  | atom p, _ => atom p
  | negAtom p, _ => negAtom p
  | bot, _ => bot
  | top, _ => top
  | var x, σ => σ x
  | conj A B, σ => conj (A.substMany σ) (B.substMany σ)
  | disj A B, σ => disj (A.substMany σ) (B.substMany σ)
  | box A, σ => box (A.substMany σ)
  | dia A, σ => dia (A.substMany σ)
  | mu x A, σ =>
      let y := A.fresh σ
      mu y (A.substMany fun z => if z = x then var y else σ z)
  | nu x A, σ =>
      let y := A.fresh σ
      nu y (A.substMany fun z => if z = x then var y else σ z)

def subst (A : Formula) (x : Var) (B : Formula) : Formula :=
  A.substMany fun z => if z = x then B else var z

end Formula

abbrev Env (M : Modal.Model.{u}) := Var → Set M.W

def update (M : Modal.Model.{u}) (ρ : Env M) (x : Var) (S : Set M.W) : Env M :=
  fun z => if z = x then S else ρ z

def box (M : Modal.Model.{u}) (S : Set M.W) : Set M.W :=
  {w | ∀ v, M.R w v → v ∈ S}

def dia (M : Modal.Model.{u}) (S : Set M.W) : Set M.W :=
  {w | ∃ v, M.R w v ∧ v ∈ S}

namespace Expected
def VarType := Type
def VarValue : VarType := PC2D1.FND04.Mu.Var

def FormulaType := Type
def FormulaValue : FormulaType := PC2D1.FND04.Mu.Formula

def Formula_fvType := Formula → Finset Var
def Formula_fvValue : Formula_fvType := PC2D1.FND04.Mu.Formula.fv

def Formula_ClosedType := Formula → Prop
def Formula_ClosedValue : Formula_ClosedType := PC2D1.FND04.Mu.Formula.Closed

def Formula_freshType := Formula → (Var → Formula) → Var
def Formula_freshValue : Formula_freshType := PC2D1.FND04.Mu.Formula.fresh

def Formula_substManyType := Formula → (Var → Formula) → Formula
def Formula_substManyValue : Formula_substManyType := PC2D1.FND04.Mu.Formula.substMany

def Formula_substType := Formula → Var → Formula → Formula
def Formula_substValue : Formula_substType := PC2D1.FND04.Mu.Formula.subst

def EnvType := Modal.Model.{u} → Type u
def EnvValue : EnvType := PC2D1.FND04.Mu.Env

def updateType := (M : Modal.Model.{u}) → Env M → Var → Set M.W → Env M
def updateValue : updateType := PC2D1.FND04.Mu.update

def boxType := (M : Modal.Model.{u}) → Set M.W → Set M.W
def boxValue : boxType := PC2D1.FND04.Mu.box

def diaType := (M : Modal.Model.{u}) → Set M.W → Set M.W
def diaValue : diaType := PC2D1.FND04.Mu.dia

end Expected
end PC2D1.FND04.Mu

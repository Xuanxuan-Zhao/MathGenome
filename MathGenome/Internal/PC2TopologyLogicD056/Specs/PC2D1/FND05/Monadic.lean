import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.EffectiveSyntax
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace PC2D1.FND05.Monadic
open EffectiveSyntax
universe u
/-- Named first-order syntax, with implication and falsity as Boolean basis. -/
inductive Form (k : ℕ) where
  | bot
  | atom (i : Fin k) (x : ℕ)
  | eq (x y : ℕ)
  | imp (p q : Form k)
  | all (x : ℕ) (p : Form k)

variable {k : ℕ}
def names : Form k → Finset ℕ
  | .bot => ∅
  | .atom _ x => {x}
  | .eq x y => {x,y}
  | .imp p q => names p ∪ names q
  | .all x p => insert x (names p)

def freeNames : Form k → Finset ℕ
  | .bot => ∅
  | .atom _ x => {x}
  | .eq x y => {x,y}
  | .imp p q => freeNames p ∪ freeNames q
  | .all x p => (freeNames p).erase x

def allowed (e : Bool) : Form k → Bool
  | .eq _ _ => e
  | .imp p q => allowed e p && allowed e q
  | .all _ p => allowed e p
  | _ => true

abbrev Color (k : ℕ) := Fin k → Bool

/-- A unary structure in characteristic-function form, on an arbitrary carrier. -/
def Holds {M : Type u} (C : M → Color k) (s : ℕ → M) : Form k → Prop
  | .bot => False
  | .atom i x => C (s x) i = true
  | .eq x y => s x = s y
  | .imp p q => Holds C s p → Holds C s q
  | .all x p => ∀ a, Holds C (Function.update s x a) p

def Sat (p : Form k) : Prop :=
  ∃ (M : Type u) (_ : Nonempty M) (C : M → Color k), ∀ s, Holds C s p

def boundSize (e : Bool) (p : Form k) :=
  (if e then max 1 (names p).card else 1) * 2^k

def smallSpec : Prop :=
  ∀ {k : ℕ} (e : Bool) (p : Form k), allowed e p = true → freeNames p = ∅ →
    (Sat.{u} p ↔ ∃ n, 0 < n ∧ n ≤ boundSize e p ∧
      ∃ C : Fin n → Color k, ∀ s, Holds C s p)

/-- Named tree codes use the shared pairing constructor. -/
def code : Form k → ℕ
  | .bot => node 4 0 0
  | .atom i x => node 6 i.val x
  | .eq x y => node 5 x y
  | .imp p q => node 7 (code p) (code q)
  | .all x p => node 8 x (code p)

def decisionSpec (test : ℕ → Bool → ℕ → Bool) : Prop :=
  ∀ k e c, test k e c = true ↔
    ∃ p : Form k, code p = c ∧ allowed e p = true ∧ freeNames p = ∅ ∧ Sat.{u} p

def decode (k : ℕ) : ℕ → Option (Form k)
  | 0 => none
  | n+1 =>
    let t := n.unpair
    let a := t.2.unpair.1
    let b := t.2.unpair.2
    match t.1 with
    | 4 => some .bot
    | 5 => some (.eq a b)
    | 6 => if h : a < k then some (.atom ⟨a,h⟩ b) else none
    | 7 => do return .imp (← decode k a) (← decode k b)
    | 8 => do return .all a (← decode k b)
    | _ => none
termination_by n => n
decreasing_by
  all_goals first
    | exact Nat.lt_succ_of_le ((Nat.unpair_left_le _).trans (Nat.unpair_right_le _))
    | exact Nat.lt_succ_of_le ((Nat.unpair_right_le _).trans (Nat.unpair_right_le _))

def eval {n : ℕ} (C : Fin n → Color k) (s : ℕ → Fin n) : Form k → Bool
  | .bot => false
  | .atom i x => C (s x) i
  | .eq x y => decide (s x = s y)
  | .imp p q => !eval C s p || eval C s q
  | .all x p => decide (∀ a : Fin n, eval C (Function.update s x a) p = true)

def search (e : Bool) (p : Form k) : Bool :=
  decide (∃ i : Fin (boundSize e p), ∃ C : Fin (i.val+1) → Color k,
    eval C (fun _ => 0) p = true)

def test (k : ℕ) (e : Bool) (c : ℕ) : Bool :=
  match decode k c with
  | none => false
  | some p => (code p == c) && allowed e p && (freeNames p == ∅) && search e p

def algorithmSpec : Prop := decisionSpec.{u} test
def injectiveSpec : Prop := ∀ k, Function.Injective (@code k)
def computableSpec : Prop := ∀ k e, Computable (test k e)
end PC2D1.FND05.Monadic

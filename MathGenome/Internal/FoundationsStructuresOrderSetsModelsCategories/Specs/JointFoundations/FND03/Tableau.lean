import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Effective
import Mathlib.Order.PiLex
import Mathlib.Data.Finset.Sort

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
open JointFoundations.FND03
namespace Specs.JointFoundations.FND03.Tableau

inductive Sym (T : Machine) (k : ℕ) : ℕ → Type
  | lt : Sym T k 2
  | head : Sym T k (k+k)
  | state : State T.q → Sym T k k
  | cell : Letter T.a → Sym T k (k+k)
  | input : Letter T.a → Sym T k k

def lang (T : Machine) (k : ℕ) : Language :=
  ⟨fun _ => Empty, Sym T k⟩

instance (T : Machine) (k : ℕ) : (lang T k).IsRelational :=
  fun _ => inferInstanceAs (IsEmpty Empty)

variable {T : Machine} {k n : ℕ} {M : Type} [(lang T k).Structure M]

def holds {l} (R : Sym T k l) (v : Fin l → M) := RelMap (L := lang T k) R v
def before (T : Machine) (k : ℕ) {M : Type} [(lang T k).Structure M] (x y : M) :=
  holds (.lt (T := T) (k := k)) ![x,y]

def Ordered (T : Machine) (k : ℕ) {M : Type} [(lang T k).Structure M] :=
  IsStrictTotalOrder M (before T k)

abbrev Index (n : ℕ) := Fin (n+1)

def Sorted (T : Machine) (e : Index n ≃ (Fin k → M)) [(lang T k).Structure M] :=
  ∀ i j, Pi.Lex (· < ·) (before T k) (e i) (e j) ↔ i < j

/-- The path uses actual one-sided configurations, including the infinite tail. -/
def Path (T : Machine) (w : ℕ → Letter T.a) (r : Index n → Config T) :=
  r 0 = ⟨T.start,0,w⟩ ∧ (r (Fin.last n)).state = 0 ∧
  (∀ t, (r t).pos ≤ n) ∧
  ∀ t : Fin n, step_value T (r t.castSucc) (r t.succ)

def Displays (e : Index n ≃ (Fin k → M)) (r : Index n → Config T) :=
  (∀ t j, holds (Sym.state (k := k) (T := T) j) (e t) ↔ (r t).state = j) ∧
  (∀ t p, holds (Sym.head (k := k) (T := T)) (Fin.append (e t) (e p)) ↔ (r t).pos = p.val) ∧
  ∀ t p a, holds (Sym.cell (k := k) (T := T) a) (Fin.append (e t) (e p)) ↔
    (r t).tape p.val = a

/-- In blank mode the extra input symbols are ignored. -/
def Prescribed (blank : Bool) (e : Index n ≃ (Fin k → M)) (w : ℕ → Letter T.a) :=
  ∀ p : Index n, ∀ a : Letter T.a,
    (if blank then a = 0 else holds (Sym.input (T := T) (k := k) a) (e p)) ↔ w p.val = a

def Correct (T : Machine) (k : ℕ) (blank : Bool) (φ : (lang T k).Sentence) : Prop :=
  (∀ (M : Type) [(lang T k).Structure M] [Finite M] [Nonempty M],
    Sentence.Realize M φ → Ordered (M := M) T k) ∧
  ∀ (M : Type) [(lang T k).Structure M] [Finite M] [Nonempty M],
    Ordered (M := M) T k → ∀ {n} (e : Index n ≃ (Fin k → M)), Sorted T e →
    (Sentence.Realize M φ ↔ ∃ w r, Prescribed (T := T) blank e w ∧ Path T w r ∧ Displays e r)

def tableau_type : Prop :=
  ∀ (k : ℕ) (blank : Bool), ∃ gen : Word → Word, Primrec gen ∧
    ∀ T : Machine, ∃ (d : ℕ) (s : Listing (lang T k) d) (φ : (lang T k).Sentence),
      gen (machineCode_value T) = sentenceCode_value s φ ∧ Correct T k blank φ ∧
      (0 < k → blank = true → (accepts_value T [] ↔
        ∃ (n : ℕ) (_ : (lang T k).Structure (Index n)), Sentence.Realize (Index n) φ))

end Specs.JointFoundations.FND03.Tableau

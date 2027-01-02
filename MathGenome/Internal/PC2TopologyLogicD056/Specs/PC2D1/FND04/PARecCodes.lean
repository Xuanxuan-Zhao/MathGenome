import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.C03_01

namespace PC2D1.FND04.PARecCodes
open Arithmetic HilbertSyntax PABase Graph FiniteRecords
variable {n : Nat}

def history (u : (Fin (n+2) → Nat) → Nat) (x : Fin n → Nat) : Nat → Nat
  | 0 => Records.empty
  | j+1 => let r := history u x j
           Records.extend r (u (Fin.snoc (Fin.snoc x j) r))

def table (u : (Fin (n+2) → Nat) → Nat) (x : Fin (n+1) → Nat) :=
  history u (Fin.init x) (x (Fin.last n))

def useAt (a : F) (x : Fin n → T) (y : T) := a.subst (slots x y)

def Coded (a : F) (f : (Fin n → Nat) → Nat) : Prop :=
  Primrec f ∧ Sigma1 a ∧ (∀ i ∈ a.fv, i ≤ n) ∧
  (∀ ρ, TrueInNat a ρ ↔ ρ 0 = f (fun i => ρ (i.val+1))) ∧
  valid (.ex 0 (a.conj (.all (n+1)
    ((useAt a (inputs n) (v (n+1))).imp (.equal (v (n+1)) (v 0))))))

local infixr:30 " ⟹ " => Formula.imp
local infixr:35 " ⋏ " => Formula.conj

def tab (a : F) (x : Fin n → T) (j r : T) := useAt a (Fin.snoc x j) r
def upd (a : F) (x : Fin n → T) (j r y : T) := tab a (Fin.snoc x j) r y

structure History (l g p : F) (u : (Fin (n+2) → Nat) → Nat) (a t : F) : Prop where
  update : Coded a u
  graph : Coded t (table u)
  base : ∀ x : Fin n → T, valid (tab t x zero (code zero zero zero))
  size : ∀ (x : Fin n → T) j r, valid (tab t x j r ⟹ at1 l r j)
  next : ∀ (x : Fin n → T) j r y s, valid (tab t x j r ⟹ upd a x j r y ⟹
    PACollect.equivalent (tab t x (succ j) s) (at2 p r y s))
  entry : ∀ (x : Fin n → T) j k r s y, valid (Arithmetic.lt j k ⟹
    tab t x j r ⟹ tab t x k s ⟹ PACollect.equivalent (at2 g s j y) (upd a x j r y))
  stable : ∀ (x : Fin n → T) i j k r s y, valid (Arithmetic.lt i j ⟹ Arithmetic.le j k ⟹
    tab t x j r ⟹ tab t x k s ⟹ at2 g r i y ⟹ at2 g s i y)

/-- A bounded loop with parameters (original tuple, stage, old table).
The update receives the position along the new row or column. -/
def along (f : PRScheme (n+3)) (x : Fin (n+4) → Nat) := f.eval (Fin.init x)

def Line (G : Family) (l g p : F) (f : PRScheme (n+3)) (t : F) : Prop :=
  ∃ a, History l g p (along f) a t ∧
    ∀ (x : Fin (n+2) → T) i r y, valid (PACollect.equivalent
      (upd a x i r y) (app G f (Fin.snoc x i) y))

/-- Stage j stores the row (j,i) for i ≤ j and the column (i,j) for i < j.
Thus the stage is the maximum of the coordinates, with the diagonal stored once. -/
def border (f h : PRScheme (n+3)) (x : Fin (n+2) → Nat) :=
  let j := Fin.init x (Fin.last n)
  Pack.pack (history (along f) x (j+1)) (history (along h) x j)

def Square (G : Family) (l g p : F) (f h : PRScheme (n+3)) : Prop :=
  ∃ row col a t, Line G l g p f row ∧ Line G l g p h col ∧
    History l g p (border f h) a t ∧
    ∀ (x : Fin n → T) j r b c, valid (
      tab row (Fin.snoc (Fin.snoc x j) r) (succ j) b ⟹
      tab col (Fin.snoc (Fin.snoc x j) r) j c ⟹ upd a x j r (pair b c))

def expected : Prop :=
  ∃ (G : Family) (left right l num stride g cut p : F),
    (∀ {m} (s : PRScheme m), Coded (G s) s.eval) ∧ Equations G ∧ Eliminates G ∧
    unary left Pack.left ∧ unary right Pack.right ∧ unary l Records.length ∧
    binary g Records.read ∧ binary p Records.extend ∧
    Laws left right l num stride g cut p ∧
    (∀ {m} (s : PRScheme (m+2)), ∃ t, History l g p s.eval (G s) t) ∧
    (∀ {m} (f h : PRScheme (m+3)), Square G l g p f h)
end PC2D1.FND04.PARecCodes

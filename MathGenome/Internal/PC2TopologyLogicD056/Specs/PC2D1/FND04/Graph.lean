import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.PRScheme
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.PARecordExist

namespace PC2D1.FND04.Graph
open Arithmetic HilbertSyntax PABase PACollect

abbrev Family := ∀ {n}, PRScheme n → F
abbrev Interpretation (M : Type) := ∀ {n}, PRScheme n → (Fin n → M) → M

/-- Output in slot zero, ordered arguments in slots one through n. -/
def slots {α : Type} {n : Nat} (x : Fin n → α) (y : α) : Nat → α
  | 0 => y
  | i+1 => if h : i < n then x ⟨i,h⟩ else y

def app (G : Family) {n} (s : PRScheme n) (x : Fin n → T) (y : T) :=
  (G s).subst (slots x y)

def inputs (n : Nat) := fun i : Fin n => v (i.val+1)
def valid (a : F) := Proves PA (close a)

def totalUnique (G : Family) {n} (s : PRScheme n) : F :=
  .ex 0 ((G s).conj (.all (n+1)
    ((app G s (inputs n) (v (n+1))).imp (.equal (v (n+1)) (v 0)))))

/-- Equations in relational form, with arbitrary terms naming intermediate
values. Totality permits introducing these values at every application. -/
structure Equations (G : Family) : Prop where
  zeroEq : ∀ {n} (x : Fin n → T) y, valid (equivalent (app G .zero x y) (.equal y zero))
  succEq : ∀ x y, valid (equivalent (app G .succ x y) (.equal y (succ (x 0))))
  projEq : ∀ {n} (i : Fin n) x y, valid (equivalent (app G (.proj i) x y) (.equal y (x i)))
  compEq : ∀ {n m} (f : PRScheme m) (g : Fin m → PRScheme n) x z y,
    valid ((finiteAnd (List.ofFn fun i => app G (g i) x (z i))).imp
      (equivalent (app G (.comp f g) x y) (app G f z y)))
  baseEq : ∀ {n} (g : PRScheme n) (h : PRScheme (n+2)) x y,
    valid (equivalent (app G (.prec g h) (Fin.snoc x zero) y) (app G g x y))
  stepEq : ∀ {n} (g : PRScheme n) (h : PRScheme (n+2)) x j z y,
    valid ((app G (.prec g h) (Fin.snoc x j) z).imp
      (equivalent (app G (.prec g h) (Fin.snoc x (succ j)) y)
        (app G h (Fin.snoc (Fin.snoc x j) z) y)))

inductive Expr where
  | var (i : Nat)
  | op {n} (o : Op n) (xs : Fin n → Expr)
  | call {n} (s : PRScheme n) (xs : Fin n → Expr)

inductive Extended where
  | eq (s t : Expr)
  | neg (a : Extended)
  | imp (a b : Extended)
  | all (i : Nat) (a : Extended)

def Expr.fv : Expr → Finset Nat
  | .var i => {i}
  | .op _ xs | .call _ xs => Finset.univ.biUnion fun i => (xs i).fv

def Extended.fv : Extended → Finset Nat
  | .eq s t => s.fv ∪ t.fv
  | .neg a => a.fv
  | .imp a b => a.fv ∪ b.fv
  | .all i a => a.fv.erase i

variable {M : Type} [(lang []).Structure M] [Nonempty M]

def Expr.val (I : Interpretation M) (ρ : Nat → M) : Expr → M
  | .var i => ρ i
  | .op o xs => FirstOrder.Language.Structure.funMap (L := lang []) o fun i => (xs i).val I ρ
  | .call s xs => I s fun i => (xs i).val I ρ

def Extended.holds (I : Interpretation M) (ρ : Nat → M) : Extended → Prop
  | .eq s t => s.val I ρ = t.val I ρ
  | .neg a => ¬ a.holds I ρ
  | .imp a b => a.holds I ρ → b.holds I ρ
  | .all i a => ∀ u, a.holds I (Function.update ρ i u)

def Interprets (G : Family) (I : Interpretation M) : Prop :=
  ∀ {n} (s : PRScheme n) x y, (G s).toFOL.Realize (slots x y) ↔ y = I s x

def Eliminates (G : Family) : Prop :=
  (∀ (N : Type) [(lang []).Structure N] [Nonempty N], Hilbert.Models PA N →
    ∃ I : Interpretation N, Interprets G I) ∧
  ∀ a : Extended, ∃ b : F, b.fv ⊆ a.fv ∧ (∀ i, Proves PA (inductionAxiom i b)) ∧
    ∀ (N : Type) [(lang []).Structure N] [Nonempty N], Hilbert.Models PA N →
      ∀ I : Interpretation N, Interprets G I → ∀ ρ, a.holds I ρ ↔ b.toFOL.Realize ρ

def Expected.representation : Prop :=
  ∃ G : Family, (∀ {n} (s : PRScheme n), Sigma1 (G s) ∧
    (∀ i ∈ (G s).fv, i ≤ n) ∧
    (∀ ρ, TrueInNat (G s) ρ ↔ ρ 0 = s.eval (fun i => ρ (i.val+1))) ∧
    valid (totalUnique G s)) ∧ Equations G ∧ Eliminates G

end PC2D1.FND04.Graph

import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.ArithCodes

namespace PC2D1.FND04.BoundedTruth
open Arithmetic HilbertSyntax SyntaxCodes

abbrev Env := List (ℕ × ℕ)
def lookup (l : Env) (i : ℕ) :=
  l.foldl (fun v p => if p.1 = i then p.2 else v) 0

inductive Matrix : Fm [] → Prop
  | eq (s t : Tm []) : Matrix (.equal s t)
  | neg {a} : Matrix a → Matrix a.neg
  | imp {a b} : Matrix a → Matrix b → Matrix (a.imp b)

/-- True denotes universal. Each block is nonempty and signs alternate. -/
def block (u : Bool) (xs : List ℕ) (a : Fm []) :=
  if u then allBlock xs a else exBlock xs a

inductive Prenex : Bool → ℕ → Fm [] → Prop
  | matrix {u k a} : Matrix a → Prenex u k a
  | more {u k a} (x : ℕ) (xs : List ℕ) :
      Prenex (!u) k a → Prenex u (k+1) (block u (x :: xs) a)

namespace Spec
open scoped Classical
def evaluation : Prop :=
  ∃ f : Env → ℕ → ℕ, Primrec₂ f ∧ ∀ l a, Matrix a →
    f l (form a) = if TrueInNat a (lookup l) then 1 else 0

def truth : Prop :=
  ∀ k : ℕ, ∃ b : Fm [], b.fv ⊆ {0} ∧
    ∀ (a : Fm []), a.fv = ∅ → (∃ u, Prenex u k a) →
      ∀ ρ : ℕ → ℕ, ρ 0 = form a → (TrueInNat b ρ ↔ TrueInNat a ρ)
end Spec
end PC2D1.FND04.BoundedTruth

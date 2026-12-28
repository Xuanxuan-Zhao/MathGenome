import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.TermSyntax
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

universe s x u
namespace JointFoundations.FND01.Tree
open UniversalAlgebra

variable {S : Signature.{s}} {X : Type x}

/-- Each occurrence contributes separately, indexed by its position. -/
def nodeCount : Term S X → ℕ
  | .var _ => 1
  | .app _ c => (∑ i, nodeCount (c i)) + 1

/-- Maximum path length in edges, with empty supremum zero. -/
def height : Term S X → ℕ
  | .var _ => 0
  | .app _ c => Finset.univ.sup (fun i => height (c i) + 1)

def Immediate (a t : Term S X) : Prop :=
  ∃ (σ : S.Symbol) (c : Fin (S.arity σ) → Term S X) (i : Fin (S.arity σ)),
    t = .app σ c ∧ a = c i

def TreeSpec : Prop :=
  ∀ (S : Signature.{s}) (X : Type x),
    (∀ t : Term S X, (∃ a, t = .var a) ∨ (∃ σ c, t = .app σ c)) ∧
    Function.Injective (Term.var (S := S) (X := X)) ∧
    (∀ (a : X) (σ : S.Symbol) (c : Fin (S.arity σ) → Term S X),
      Term.var a ≠ Term.app σ c) ∧
    (∀ (σ τ : S.Symbol) (c : Fin (S.arity σ) → Term S X)
        (d : Fin (S.arity τ) → Term S X),
      Term.app σ c = Term.app τ d ↔ σ = τ ∧ HEq c d) ∧
    (∀ t : Term S X, height t < nodeCount t) ∧
    (∀ a t : Term S X, Immediate a t →
      height a < height t ∧ nodeCount a < nodeCount t) ∧
    WellFounded (Immediate (S := S) (X := X))

def Equations {B : Type u} (M : UniversalAlgebra.Algebra S B) (v : X → B)
    (f : Term S X → B) : Prop :=
  (∀ a, f (.var a) = v a) ∧
  ∀ σ c, f (.app σ c) = M.op σ (fun i => f (c i))

def EvaluationSpec : Prop :=
  ∀ (S : Signature.{s}) (X : Type x) (B : Type u)
    (M : UniversalAlgebra.Algebra S B) (v : X → B),
    Equations M v (Term.eval M v) ∧
    ∀ f, Equations M v f → f = Term.eval M v

end JointFoundations.FND01.Tree

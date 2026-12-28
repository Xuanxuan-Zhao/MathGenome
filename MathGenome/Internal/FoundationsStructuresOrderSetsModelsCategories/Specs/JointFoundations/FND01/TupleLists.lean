import Mathlib.Data.List.OfFn

namespace JointFoundations.FND01.TupleLists

universe u v

abbrev Tuple (A : Type u) := Σ n : ℕ, Fin n → A

variable {A : Type u}

def nil : Tuple A := ⟨0, Fin.elim0⟩

def prepend (a : A) (t : Tuple A) : Tuple A :=
  ⟨t.1 + 1, Fin.cons a t.2⟩

def listEquiv (A : Type u) : Tuple A ≃ List A :=
  List.equivSigmaTuple.symm

namespace Specs

def correspondence : Prop :=
  ∀ (A : Type u), (∀ t : Tuple A, (listEquiv A t).length = t.1) ∧
    listEquiv A nil = [] ∧
    (∀ (a : A) (t : Tuple A), listEquiv A (prepend a t) = a :: listEquiv A t)

def decomposition : Prop :=
  ∀ (A : Type u), (∀ (a : A) (t : Tuple A), prepend a t ≠ nil) ∧
    (∀ t : Tuple A, t = nil ∨ ∃! p : A × Tuple A, t = prepend p.1 p.2)

def recursion : Prop :=
  ∀ (A : Type u) (B : Type v) (e : B) (h : A × B → B),
    ∃! f : Tuple A → B, f nil = e ∧ ∀ a t, f (prepend a t) = h (a, f t)

end Specs
end JointFoundations.FND01.TupleLists

import Mathlib.Basic.ExistsUnique
import Mathlib.Logic.Function.Defs

namespace Specs.JointFoundations.FND01.QuotientOperations

universe u v

def tuple_surjective : Prop :=
  ∀ {X : Type u} (s : Setoid X) (n : Nat),
    Function.Surjective (fun t : Fin n → X => Quotient.mk s ∘ t)

def independent : Prop :=
  ∀ {X : Type u} (s : Setoid X) {n : Nat} (op : (Fin n → X) → X),
    (∀ a b, (∀ i, s.r (a i) (b i)) → s.r (op a) (op b)) →
    ∀ a b : Fin n → X, Quotient.mk s ∘ a = Quotient.mk s ∘ b →
      Quotient.mk s (op a) = Quotient.mk s (op b)

def unique_descent : Prop :=
  ∀ {X : Type u} (s : Setoid X) {n : Nat} (op : (Fin n → X) → X),
    (∀ a b, (∀ i, s.r (a i) (b i)) → s.r (op a) (op b)) →
    ∃! g : (Fin n → Quotient s) → Quotient s,
      ∀ t, Quotient.mk s (op t) = g (Quotient.mk s ∘ t)

def unique_family_descent : Prop :=
  ∀ {X : Type u} (s : Setoid X) {I : Type v} (arity : I → Nat)
    (op : ∀ j, (Fin (arity j) → X) → X),
    (∀ j a b, (∀ i, s.r (a i) (b i)) → s.r (op j a) (op j b)) →
    ∃! g : ∀ j, (Fin (arity j) → Quotient s) → Quotient s,
      ∀ j t, Quotient.mk s (op j t) = g j (Quotient.mk s ∘ t)

end Specs.JointFoundations.FND01.QuotientOperations

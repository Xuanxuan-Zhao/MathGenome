import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.QuotientOperations
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND01.C02_02
import Mathlib.Data.Fin.Tuple.Basic

namespace JointFoundations.FND01.QuotientOperations

universe u v
variable {X : Type u} (s : Setoid X)

theorem tuple_surjective (n : Nat) :
    Function.Surjective (fun t : Fin n → X => Quotient.mk s ∘ t) := by
  induction n with
  | zero =>
    intro z
    exact ⟨Fin.elim0, funext fun i => Fin.elim0 i⟩
  | succ n ih =>
    intro z
    obtain ⟨x, hx⟩ := C02_02.projection_surjective s (z 0)
    obtain ⟨t, ht⟩ := ih (fun i => z i.succ)
    refine ⟨Fin.cons x t, ?_⟩
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Function.comp_apply, Fin.cons_zero] using hx
    · simpa only [Function.comp_apply, Fin.cons_succ] using congrFun ht j

theorem independent {n : Nat} (op : (Fin n → X) → X)
    (h : ∀ a b, (∀ i, s.r (a i) (b i)) → s.r (op a) (op b))
    (a b : Fin n → X) (e : Quotient.mk s ∘ a = Quotient.mk s ∘ b) :
    Quotient.mk s (op a) = Quotient.mk s (op b) :=
  Quotient.sound (h a b fun i => (C02_02.projection_eq_iff s _ _).mp (congrFun e i))

theorem unique_descent {n : Nat} (op : (Fin n → X) → X)
    (h : ∀ a b, (∀ i, s.r (a i) (b i)) → s.r (op a) (op b)) :
    ∃! g : (Fin n → Quotient s) → Quotient s,
      ∀ t, Quotient.mk s (op t) = g (Quotient.mk s ∘ t) := by
  -- Select only the uniquely determined output class for each input.
  have output (z : Fin n → Quotient s) :
      ∃ y : Quotient s, ∀ t, Quotient.mk s ∘ t = z → Quotient.mk s (op t) = y := by
    obtain ⟨a, ha⟩ := tuple_surjective s n z
    exact ⟨Quotient.mk s (op a), fun t ht => independent s op h t a (ht.trans ha.symm)⟩
  refine ⟨fun z => (output z).choose, fun t => (output _).choose_spec t rfl, ?_⟩
  intro g hg
  funext z
  obtain ⟨t, ht⟩ := tuple_surjective s n z
  exact (congrArg g ht).symm.trans ((hg t).symm.trans ((output z).choose_spec t ht))

theorem unique_family_descent {I : Type v} (arity : I → Nat)
    (op : ∀ j, (Fin (arity j) → X) → X)
    (h : ∀ j a b, (∀ i, s.r (a i) (b i)) → s.r (op j a) (op j b)) :
    ∃! g : ∀ j, (Fin (arity j) → Quotient s) → Quotient s,
      ∀ j t, Quotient.mk s (op j t) = g j (Quotient.mk s ∘ t) := by
  have d (j : I) := unique_descent s (op j) (h j)
  refine ⟨fun j => (d j).exists.choose, fun j => (d j).exists.choose_spec, ?_⟩
  intro g hg
  exact funext fun j => (d j).unique (hg j) (d j).exists.choose_spec

end JointFoundations.FND01.QuotientOperations

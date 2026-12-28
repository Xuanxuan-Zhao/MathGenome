import Mathlib.Data.Set.Operations
import Mathlib.Logic.Equiv.Sum

universe u v

def Specs.JointFoundations.FND01.fiberDecomposition : Prop :=
  ∀ {X : Type u} {Y : Type v} (f : X → Y),
    (∃ e : (Σ y : Y, {x : X // f x = y}) ≃ X,
      (∀ p, e p = p.2.val) ∧
      (∀ x, e.symm x = ⟨f x, x, rfl⟩) ∧
      f ∘ e = Sigma.fst) ∧
    (∃ e : (Σ y : Set.range f, {x : X // f x = y.val}) ≃ X,
      (∀ p, e p = p.2.val) ∧
      (∀ x, e.symm x = ⟨Set.rangeFactorization f x, x, rfl⟩) ∧
      Set.rangeFactorization f ∘ e = Sigma.fst ∧
      f ∘ e = Subtype.val ∘ Sigma.fst)

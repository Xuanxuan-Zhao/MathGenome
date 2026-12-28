import Mathlib.Logic.Equiv.Defs

namespace Specs.JointFoundations.FND01.C01_02

universe u v w

def productUniversal : Prop :=
  ∀ {I : Type u} (X : I → Type v) {Z : Type w} (a : ∀ i, Z → X i),
    let p := fun (i : I) (s : ∀ j, X j) => s i
    ∃ f : Z → ∀ i, X i, (∀ i, p i ∘ f = a i) ∧
      (∀ z i, f z i = a i z) ∧
      ∀ g : Z → ∀ i, X i, (∀ i, p i ∘ g = a i) → g = f

def sumUniversal : Prop :=
  ∀ {I : Type u} (X : I → Type v) {Z : Type w} (b : ∀ i, X i → Z),
    let j := fun (i : I) (x : X i) => (⟨i, x⟩ : Sigma X)
    ∃ f : Sigma X → Z, (∀ i, f ∘ j i = b i) ∧
      (∀ i x, f ⟨i, x⟩ = b i x) ∧
      ∀ g : Sigma X → Z, (∀ i, g ∘ j i = b i) → g = f

def productReindex : Prop :=
  ∀ {I : Type u} (X : I → Type v) {J : Type w} (e : J ≃ I),
    ∃ E : (∀ i, X i) ≃ (∀ j, X (e j)),
      (∀ s j, E s j = s (e j)) ∧
      (∀ t i, E.symm t i = (e.apply_symm_apply i ▸ t (e.symm i)))

def sumReindex : Prop :=
  ∀ {I : Type u} (X : I → Type v) {J : Type w} (e : J ≃ I),
    ∃ E : (Σ j, X (e j)) ≃ Sigma X,
      (∀ j x, E ⟨j, x⟩ = ⟨e j, x⟩) ∧
      (∀ i x, E.symm ⟨i, x⟩ = ⟨e.symm i, (e.apply_symm_apply i).symm ▸ x⟩)

def emptyIndex : Prop :=
  ∀ {I : Type u} (X : I → Type v), IsEmpty I →
    (∃ s : ∀ i, X i, ∀ t : ∀ i, X i, t = s) ∧ IsEmpty (Sigma X)

end Specs.JointFoundations.FND01.C01_02

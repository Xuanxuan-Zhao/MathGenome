import Mathlib.ModelTheory.ElementarySubstructures

open FirstOrder FirstOrder.Language
universe u v w w'
namespace Specs.JointFoundations.FND03

def witnessCriterion_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
    (A : L.Substructure M) [Nonempty A],
    A.IsElementary ↔
      ∀ {α : Type} {n : ℕ} (p : L.BoundedFormula α (n + 1)) (s : α → A) (a : Fin n → A),
        p.ex.Realize (Subtype.val ∘ s) (Subtype.val ∘ a) →
          ∃ b : A, p.Realize (Subtype.val ∘ s) (Fin.snoc (Subtype.val ∘ a) (b : M))

def elementaryIffRange_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
    {N : Type w'} [L.Structure N] [Nonempty N] (f : M ↪[L] N),
    (∀ {α : Type} (p : L.Formula α) (a : α → M), p.Realize (f ∘ a) ↔ p.Realize a) ↔
      f.toHom.range.IsElementary

end Specs.JointFoundations.FND03

import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Fork

open FirstOrder FirstOrder.Language Cardinal JointFoundations.FND03
universe u v w t z i
namespace Specs.JointFoundations.FND03

/-- Unpack a dividing witness, retaining its particular uniform bound k.
The map p permits repetitions and fixed parameters, including an empty projection. -/
def fullWitness_type : Prop :=
  ∀ {L : Language.{u,v}} {T : L.Theory} {M : Type w} [L.Structure M] [Nonempty M]
    {κ : Cardinal.{w}}, IsAmbient_value T M κ →
    ∀ (A : Set M), #A < κ → ∀ {β : Type z}, lift.{w} (#β) < lift.{z} κ →
    ∀ (b : β → M) {α : Type t} {n : ℕ} (φ : L.Formula (α ⊕ Fin n))
      (p : Fin n → A ⊕ β) {I : Type i} [LinearOrder I] [Infinite I]
      (s : I → Fin n → M) (i₀ : I),
      s i₀ = Sum.elim Subtype.val b ∘ p →
      IsIndiscernibleOver_value L A s →
      ∀ k : ℕ, (∀ j : Fin k → I, Function.Injective j →
        ¬ ∃ a : α → M, ∀ r, φ.Realize (Sum.elim a (s (j r)))) →
      ∃ d : ℕ → β → M, d 0 = b ∧ IsIndiscernibleOver_value L A d ∧
        ∀ j : Fin k → ℕ, Function.Injective j →
          ¬ ∃ a : α → M, ∀ r,
            φ.Realize (Sum.elim a (Sum.elim Subtype.val (d (j r)) ∘ p))

end Specs.JointFoundations.FND03

import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.FullWitness

open FirstOrder FirstOrder.Language Cardinal Set JointFoundations.FND03
universe u v w t z
namespace Specs.JointFoundations.FND03

-- As in DividesOver, represent each small order in the universe of M.
def relativeIndisc_type : Prop :=
  ∀ {L : Language.{u,v}} {T : L.Theory} {M : Type w} [L.Structure M] [Nonempty M]
    {κ : Cardinal.{w}}, IsAmbient_value T M κ →
    ∀ (A : Set M), #A < κ → ∀ {α : Type t} {β : Type z},
    lift.{w} (#α) < lift.{t} κ → lift.{w} (#β) < lift.{z} κ →
    ∀ (a : α → M) (b : β → M),
    (¬ TypeDividesOver_value L κ A ((namedTheory L (A ∪ range b)).typeOf a)) ↔
    ∀ {I : Type w} [LinearOrder I] [Infinite I], #I < κ →
      ∀ (s : I → β → M) (i₀ : I), (∀ i, i₀ ≤ i) → s i₀ = b →
      IsIndiscernibleOver_value L A s →
      ∃ r : I → β → M, r i₀ = b ∧
        (namedTheory L (A ∪ range b)).typeOf (Function.uncurry r) =
        (namedTheory L (A ∪ range b)).typeOf (Function.uncurry s) ∧
        IsIndiscernibleOver_value L (A ∪ range a) r

def concatNondividing_type : Prop :=
  ∀ {L : Language.{u,v}} {T : L.Theory} {M : Type w} [L.Structure M] [Nonempty M]
    {κ : Cardinal.{w}}, IsAmbient_value T M κ →
    ∀ (A B : Set M), A ⊆ B → #B < κ → ∀ {α : Type t} {β : Type z},
    lift.{w} (#α) < lift.{t} κ → lift.{w} (#β) < lift.{z} κ →
    ∀ (a : α → M) (d : β → M),
    ¬ TypeDividesOver_value L κ A ((namedTheory L B).typeOf a) →
    ¬ TypeDividesOver_value L κ (A ∪ range a) ((namedTheory L (B ∪ range a)).typeOf d) →
    ¬ TypeDividesOver_value L κ A ((namedTheory L B).typeOf (Sum.elim a d))

def dividesOver_union_type : Prop :=
  ∀ {L : Language.{u,v}} {T : L.Theory} {M : Type w} [L.Structure M] [Nonempty M]
    {κ : Cardinal.{w}}, IsAmbient_value T M κ →
    ∀ (A : Set M), #A < κ → ∀ {α : Type t} {β : Type z},
    lift.{w} (#β) < lift.{z} κ →
    ∀ (c : β → M) {n : ℕ} (φ : L.Formula (α ⊕ Fin n)) (b : Fin n → M),
    DividesOver_value L κ A φ b →
    ¬ TypeDividesOver_value L κ A ((namedTheory L (A ∪ range b)).typeOf c) →
    DividesOver_value L κ (A ∪ range c) φ b

end Specs.JointFoundations.FND03

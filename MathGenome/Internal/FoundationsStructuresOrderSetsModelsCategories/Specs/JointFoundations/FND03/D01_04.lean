import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.ChangeParam

open FirstOrder FirstOrder.Language Cardinal Order Set JointFoundations.FND03
universe u t z w
namespace Specs.JointFoundations.FND03

/-- Independence theorem over a model. The size bound μ covers the model and
the three tuple arities, with κ chosen for extraction as in D01-03. -/
def independenceTheorem_type : Prop :=
  ∀ {L : Language.{u,u}} {T : L.Theory} {M : Type u} [L.Structure M] [Nonempty M]
    {κ μ : Cardinal.{u}}, IsAmbient_value T M κ → SimpleTheory_value T →
    tau_value L ≤ μ → μ < κ → succ (tau_value L) < κ → extractionLength (2 ^ μ) ≤ κ →
    ∀ (S : L.ElementarySubstructure M), #(S : Set M) ≤ μ →
    ∀ {α : Type t} {β : Type z} {γ : Type w},
    lift.{u} (#α) ≤ lift.{t} μ → lift.{u} (#β) ≤ lift.{z} μ → lift.{u} (#γ) ≤ lift.{w} μ →
    ∀ (a : α → M) (b : β → M) (c d : γ → M),
    IndependentOver_value L κ (S : Set M) a (range b) →
    IndependentOver_value L κ (S : Set M) c (range a) →
    IndependentOver_value L κ (S : Set M) d (range b) →
    (namedTheory L (S : Set M)).typeOf c = (namedTheory L (S : Set M)).typeOf d →
    ∃ e : γ → M, IndependentOver_value L κ (S : Set M) e (range a ∪ range b) ∧
      (namedTheory L ((S : Set M) ∪ range a)).typeOf e =
        (namedTheory L ((S : Set M) ∪ range a)).typeOf c ∧
      (namedTheory L ((S : Set M) ∪ range b)).typeOf e =
        (namedTheory L ((S : Set M) ∪ range b)).typeOf d

end Specs.JointFoundations.FND03

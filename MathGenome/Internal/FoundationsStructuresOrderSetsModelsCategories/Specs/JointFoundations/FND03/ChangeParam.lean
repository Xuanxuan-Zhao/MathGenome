import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.UnionIndisc
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Coheir
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Extraction

open FirstOrder FirstOrder.Language Cardinal Order Set JointFoundations.FND03
universe u t z w i

namespace JointFoundations.FND03

/-- The conjunction entails no finite disjunction of dividing instances.
The leftmost summand names parameters from the base. -/
def NonforkingConjunction (L : Language.{u,u}) {M : Type u} [L.Structure M] [Nonempty M]
    (κ : Cardinal.{u}) (A : Set M) {α : Type t} {β : Type z} {γ : Type w}
    (φ : L.Formula (A ⊕ (γ ⊕ α))) (a : α → M)
    (ψ : L.Formula (A ⊕ (γ ⊕ β))) (b : β → M) : Prop :=
  ∀ (d : ℕ) (m : Fin d → ℕ) (θ : ∀ j, L.Formula (γ ⊕ Fin (m j)))
    (c : ∀ j, Fin (m j) → M),
    (∀ j, Specs.JointFoundations.FND03.DividesOver_value L κ A (θ j) (c j)) →
    ∃ x : γ → M, φ.Realize (Sum.elim Subtype.val (Sum.elim x a)) ∧
      ψ.Realize (Sum.elim Subtype.val (Sum.elim x b)) ∧
      ∀ j, ¬ (θ j).Realize (Sum.elim x (c j))

end JointFoundations.FND03

namespace Specs.JointFoundations.FND03

def liftIndiscPair_type : Prop :=
  ∀ {L : Language.{u,u}} {T : L.Theory} {M : Type u} [L.Structure M] [Nonempty M]
    {κ μ : Cardinal.{u}}, IsAmbient_value T M κ → SimpleTheory_value T →
    tau_value L ≤ μ → μ < κ → succ (tau_value L) < κ → extractionLength (2 ^ μ) ≤ κ →
    ∀ {A : Set M}, #A ≤ μ → ∀ {α : Type t} {β : Type z},
    lift.{u} (#α) ≤ lift.{t} μ → lift.{u} (#β) ≤ lift.{z} μ →
    ∀ {I : Type i} [LinearOrder I] [Infinite I] (s : I → β → M) (j k : I), j < k →
    IsIndiscernibleOver_value L A s → ∀ a : α → M,
    IndependentOver_value L κ (A ∪ range (s j)) a (range (s k)) →
    ∃ (r : ℕ → β ⊕ α → M) (a' : α → M), IsIndiscernibleOver_value L A r ∧
      r 0 = Sum.elim (s j) a ∧ r 1 = Sum.elim (s k) a'

def changeParamIndisc_type : Prop :=
  ∀ {L : Language.{u,u}} {T : L.Theory} {M : Type u} [L.Structure M] [Nonempty M]
    {κ μ : Cardinal.{u}}, IsAmbient_value T M κ → SimpleTheory_value T →
    tau_value L ≤ μ → μ < κ → succ (tau_value L) < κ → extractionLength (2 ^ μ) ≤ κ →
    ∀ {A : Set M}, #A ≤ μ → ∀ {α : Type t} {β : Type z},
    lift.{u} (#α) ≤ lift.{t} μ → lift.{u} (#β) ≤ lift.{z} μ →
    ∀ {I : Type i} [LinearOrder I] [Infinite I] (s : I → β → M) (j k : I), j < k →
    IsIndiscernibleOver_value L A s → ∀ a : α → M,
    IndependentOver_value L κ (A ∪ range (s j)) a (range (s k)) →
    ∀ {γ : Type w}, lift.{u} (#γ) ≤ lift.{w} μ →
    ∀ (φ : L.Formula (A ⊕ (γ ⊕ α))) (ψ : L.Formula (A ⊕ (γ ⊕ β))),
    NonforkingConjunction L κ A φ a ψ (s j) → NonforkingConjunction L κ A φ a ψ (s k)

def changeParamModel_type : Prop :=
  ∀ {L : Language.{u,u}} {T : L.Theory} {M : Type u} [L.Structure M] [Nonempty M]
    {κ μ : Cardinal.{u}}, IsAmbient_value T M κ → SimpleTheory_value T →
    tau_value L ≤ μ → μ < κ → succ (tau_value L) < κ → extractionLength (2 ^ μ) ≤ κ →
    ∀ (S : L.ElementarySubstructure M), #(S : Set M) ≤ μ → ∀ {α : Type t} {β : Type z},
    lift.{u} (#α) ≤ lift.{t} μ → lift.{u} (#β) ≤ lift.{z} μ →
    ∀ (a : α → M) (b b' : β → M),
    (namedTheory L (S : Set M)).typeOf b = (namedTheory L (S : Set M)).typeOf b' →
    IndependentOver_value L κ (S : Set M) a (range b ∪ range b') →
    ∀ {γ : Type w}, lift.{u} (#γ) ≤ lift.{w} μ →
    ∀ (φ : L.Formula ((S : Set M) ⊕ (γ ⊕ α))) (ψ : L.Formula ((S : Set M) ⊕ (γ ⊕ β))),
    NonforkingConjunction L κ (S : Set M) φ a ψ b → NonforkingConjunction L κ (S : Set M) φ a ψ b'

end Specs.JointFoundations.FND03

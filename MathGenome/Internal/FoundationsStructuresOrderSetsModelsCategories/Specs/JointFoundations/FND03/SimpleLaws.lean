import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Kim
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.ExtensionBase
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.LongExtract

open FirstOrder FirstOrder.Language Cardinal Order Set JointFoundations.FND03
universe u t
namespace Specs.JointFoundations.FND03

/- μ bounds the language, base sets and tuple lengths used for extraction.
The ambient degree accommodates the extraction order and Kim's stretch
(paper L10126–27, L10499–10523). -/

def morleyOver_type : Prop :=
  ∀ {L : Language.{u,u}} {T : L.Theory} {M : Type u} [L.Structure M] [Nonempty M]
    {κ μ : Cardinal.{u}}, IsAmbient_value T M κ → SimpleTheory_value T →
    tau_value L ≤ μ → μ < κ → succ (tau_value L) < κ → extractionLength (2 ^ μ) ≤ κ →
    ∀ {A C : Set M}, #A ≤ μ → #C ≤ μ → ∀ {α : Type t}, lift.{u} (#α) ≤ lift.{t} μ → ∀ b : α → M,
      IndependentOver_value L κ A b C → ∃ s : ℕ → α → M, s 0 = b ∧
        IsIndiscernibleOver_value L (A ∪ C) s ∧ IsMorleySequence_value L κ A s

def morleyType_type : Prop :=
  ∀ {L : Language.{u,u}} {T : L.Theory} {M : Type u} [L.Structure M] [Nonempty M]
    {κ μ : Cardinal.{u}}, IsAmbient_value T M κ → SimpleTheory_value T →
    tau_value L ≤ μ → μ < κ → succ (tau_value L) < κ → extractionLength (2 ^ μ) ≤ κ →
    ∀ {A : Set M}, #A ≤ μ → ∀ {α : Type t}, lift.{u} (#α) ≤ lift.{t} μ →
      ∀ p : (namedTheory L A).CompleteType α, ∃ s : ℕ → α → M,
        IsMorleySequence_value L κ A s ∧ ∀ i, (namedTheory L A).typeOf (s i) = p

def forks_iff_divides_type : Prop :=
  ∀ {L : Language.{u,u}} {T : L.Theory} {M : Type u} [L.Structure M] [Nonempty M]
    {κ μ : Cardinal.{u}}, IsAmbient_value T M κ → SimpleTheory_value T →
    tau_value L ≤ μ → μ < κ → succ (tau_value L) < κ → extractionLength (2 ^ μ) ≤ κ →
    ∀ {A : Set M}, #A ≤ μ → ∀ {α : Type t} {n : ℕ}
      (φ : L.Formula (α ⊕ Fin n)) (b : Fin n → M),
        ForksOver_value L κ A φ b ↔ DividesOver_value L κ A φ b

def typeForks_iff_divides_type : Prop :=
  ∀ {L : Language.{u,u}} {T : L.Theory} {M : Type u} [L.Structure M] [Nonempty M]
    {κ μ : Cardinal.{u}}, IsAmbient_value T M κ → SimpleTheory_value T →
    tau_value L ≤ μ → μ < κ → succ (tau_value L) < κ → extractionLength (2 ^ μ) ≤ κ →
    ∀ {A : Set M}, #A ≤ μ → ∀ {B : Set M} {α : Type t}
      (p : (namedTheory L B).CompleteType α),
        TypeForksOver_value L κ A p ↔ TypeDividesOver_value L κ A p

def independent_symm_type : Prop :=
  ∀ {L : Language.{u,u}} {T : L.Theory} {M : Type u} [L.Structure M] [Nonempty M]
    {κ μ : Cardinal.{u}}, IsAmbient_value T M κ → SimpleTheory_value T →
    tau_value L ≤ μ → μ < κ → succ (tau_value L) < κ → extractionLength (2 ^ μ) ≤ κ →
    ∀ {A B C : Set M}, #A ≤ μ → #B ≤ μ → #C ≤ μ →
      SetsIndependentOver_value L κ A B C → SetsIndependentOver_value L κ A C B

def independent_trans_type : Prop :=
  ∀ {L : Language.{u,u}} {T : L.Theory} {M : Type u} [L.Structure M] [Nonempty M]
    {κ μ : Cardinal.{u}}, IsAmbient_value T M κ → SimpleTheory_value T →
    tau_value L ≤ μ → μ < κ → succ (tau_value L) < κ → extractionLength (2 ^ μ) ≤ κ →
    ∀ {A B C : Set M}, A ⊆ B → B ⊆ C → #B ≤ μ → #C ≤ μ →
      ∀ {α : Type t}, lift.{u} (#α) ≤ lift.{t} μ → ∀ a : α → M, IndependentOver_value L κ A a B →
        IndependentOver_value L κ B a C → IndependentOver_value L κ A a C

def localCharacter_type : Prop :=
  ∀ {L : Language.{u,u}} {T : L.Theory} {M : Type u} [L.Structure M] [Nonempty M]
    {κ μ : Cardinal.{u}}, IsAmbient_value T M κ → SimpleTheory_value T →
    tau_value L ≤ μ → μ < κ → succ (tau_value L) < κ → extractionLength (2 ^ μ) ≤ κ →
    ∀ {B : Set M}, #B < κ → ∀ {n : ℕ} (p : TypesOver L B n),
      ∃ A : Set M, A ⊆ B ∧ #A ≤ tau_value L ∧ ¬ TypeForksOver_value L κ A p

end Specs.JointFoundations.FND03

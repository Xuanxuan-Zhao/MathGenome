import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.SimpleLaws

open FirstOrder FirstOrder.Language Cardinal Order Set JointFoundations.FND03
universe u t z
namespace Specs.JointFoundations.FND03

/- As in complete_nonforking, each finite conjunction escapes every
finite disjunction of dividing formulas. Pull the common realization
back along each transport of the first parameter tuple. -/

def unionMorley_type : Prop :=
  ∀ {L : Language.{u,u}} {T : L.Theory} {M : Type u} [L.Structure M] [Nonempty M]
    {κ μ : Cardinal.{u}}, IsAmbient_value T M κ → SimpleTheory_value T →
    tau_value L ≤ μ → μ < κ → succ (tau_value L) < κ → extractionLength (2 ^ μ) ≤ κ →
    ∀ {A : Set M}, #A ≤ μ → ∀ {α : Type t} {β : Type z},
    lift.{u} (#α) ≤ lift.{t} μ → lift.{u} (#β) ≤ lift.{z} μ →
    ∀ (s : ℕ → β → M), IsMorleySequence_value L κ A s →
    ∀ (p : Set (L[[↥(A ∪ range (s 0))]].Formula α)),
    (∀ (F : Finset p) (d : ℕ) (m : Fin d → ℕ) (ψ : ∀ i, L.Formula (α ⊕ Fin (m i)))
      (c : ∀ i, Fin (m i) → M), (∀ i, DividesOver_value L κ A (ψ i) (c i)) →
      ∃ a : α → M, (∀ φ ∈ F, φ.val.Realize a) ∧ ∀ i, ¬ (ψ i).Realize (Sum.elim a (c i))) →
    ∃ x : α → M, IndependentOver_value L κ A x (range (Function.uncurry s)) ∧
      ∀ i : ℕ, ∀ e : M ≃[L] M, (∀ m ∈ A, e m = m) → ⇑e ∘ s 0 = s i →
        ∀ φ ∈ p, φ.Realize (⇑e.symm ∘ x)

def unionIndisc_type : Prop :=
  ∀ {L : Language.{u,u}} {T : L.Theory} {M : Type u} [L.Structure M] [Nonempty M]
    {κ μ : Cardinal.{u}}, IsAmbient_value T M κ → SimpleTheory_value T →
    tau_value L ≤ μ → μ < κ → succ (tau_value L) < κ → extractionLength (2 ^ μ) ≤ κ →
    ∀ {A : Set M}, #A ≤ μ → ∀ {α : Type t} {β : Type z},
    lift.{u} (#α) ≤ lift.{t} μ → lift.{u} (#β) ≤ lift.{z} μ →
    ∀ (s : ℕ → β → M), IsIndiscernibleOver_value L A s →
    ∀ (p : Set (L[[↥(A ∪ range (s 0))]].Formula α)),
    (∀ (F : Finset p) (d : ℕ) (m : Fin d → ℕ) (ψ : ∀ i, L.Formula (α ⊕ Fin (m i)))
      (c : ∀ i, Fin (m i) → M), (∀ i, DividesOver_value L κ A (ψ i) (c i)) →
      ∃ a : α → M, (∀ φ ∈ F, φ.val.Realize a) ∧ ∀ i, ¬ (ψ i).Realize (Sum.elim a (c i))) →
    ∃ x : α → M, IndependentOver_value L κ A x (range (Function.uncurry s)) ∧
      ∀ i : ℕ, ∀ e : M ≃[L] M, (∀ m ∈ A, e m = m) → ⇑e ∘ s 0 = s i →
        ∀ φ ∈ p, φ.Realize (⇑e.symm ∘ x)

end Specs.JointFoundations.FND03

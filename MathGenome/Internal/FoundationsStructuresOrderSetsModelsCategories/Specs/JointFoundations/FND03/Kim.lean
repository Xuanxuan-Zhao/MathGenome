import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.RelativeIndisc

open FirstOrder FirstOrder.Language Cardinal Set Order
universe u v
namespace Specs.JointFoundations.FND03

/-- The ambient degree accommodates the reverse successor stretch (L10126–27).
Use the uniform finite form of inconsistency (L10130–31). -/
def kimLemma_type : Prop :=
  ∀ {L : Language.{u,v}} {T : L.Theory} {M : Type (max u v)} [L.Structure M] [Nonempty M]
    {κ : Cardinal.{max u v}}, IsAmbient_value T M κ → succ (tau_value L) < κ →
    SimpleTheory_value T → ∀ (A : Set M), #A < κ → ∀ {m n : ℕ}
    (φ : L.Formula (Fin m ⊕ Fin n)) (s : ℕ → Fin n → M),
    IsMorleySequence_value L κ A s → DividesOver_value L κ A φ (s 0) →
    ∃ k : ℕ, 0 < k ∧ ∀ j : Fin k → ℕ, Function.Injective j →
      ¬ ∃ a : Fin m → M, ∀ r, φ.Realize (Sum.elim a (s (j r)))

end Specs.JointFoundations.FND03

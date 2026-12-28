import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Indisc

open FirstOrder FirstOrder.Language
universe u v w t i j
namespace Specs.JointFoundations.FND03

/-- Extraction, with stretching both on the full tuple and simultaneously
on every indiscernible finite projection. Unit coordinates give the element case. -/
def extractIndiscernible_type : Prop :=
  ∀ (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M]
    (A : Set M) {α : Type t} {I : Type i} [LinearOrder I] [Infinite I]
    (s : I → α → M) (J : Type j) [LinearOrder J] [Infinite J],
    ∃ (N : Type (max u v w t j)) (_ : L.Structure N) (_ : Nonempty N)
      (e : M ↪ₑ[L] N) (r : J → α → N),
      IsIndiscernibleOver_value L (e '' A) r ∧
      IsFinitelyBasedOver_value L (e '' A) (fun i => e ∘ s i) r ∧
      (∀ a : α, Function.Injective (fun i => s i a) → Function.Injective (fun j => r j a)) ∧
      (IsIndiscernibleOver_value L A s →
        IsStretchOver_value L (e '' A) (fun i => e ∘ s i) r) ∧
      ∀ (k : ℕ) (p : Fin k → α),
        IsIndiscernibleOver_value L A (fun i => s i ∘ p) →
        IsStretchOver_value L (e '' A) (fun i => e ∘ s i ∘ p) (fun j => r j ∘ p)

end Specs.JointFoundations.FND03

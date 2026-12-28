import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Stability

open FirstOrder FirstOrder.Language Cardinal JointFoundations.FND03
universe u v w
namespace Specs.JointFoundations.FND03

def orderPatternOfFinite_type : Prop :=
  ∀ {L : Language.{u,v}} {T : L.Theory} {m n : ℕ} {φ : L.Formula (Fin m ⊕ Fin n)},
    HasOrderProperty_value T φ → ∀ (I : Type w) [LinearOrder I],
    ∃ (M : Theory.ModelType.{u,v,max u v w} T)
      (a : I → Fin m → M) (b : I → Fin n → M), OrderPattern_value φ a b

def manyOrderTypes_type : Prop :=
  ∀ {L : Language.{u,v}} {T : L.Theory} {m n : ℕ} {φ : L.Formula (Fin m ⊕ Fin n)},
    HasOrderProperty_value T φ → ∀ κ : Cardinal.{w}, ℵ₀ ≤ κ →
    ∃ (M : Theory.ModelType.{u,v,max u v w} T) (A : Set M),
      #A ≤ Cardinal.lift.{max u v} κ ∧
      Cardinal.lift.{max u v} κ < #(localTypes_value φ A) ∧
      Cardinal.lift.{max u v} κ < #(TypesOver L A m)

end Specs.JointFoundations.FND03

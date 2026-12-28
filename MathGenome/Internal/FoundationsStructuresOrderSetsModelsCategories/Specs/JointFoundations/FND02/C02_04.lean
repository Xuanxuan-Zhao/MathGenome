import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C02_02

universe w
namespace JointFoundations.FND02.Core
open OrdinalRec
variable {M : Type w} (E F : M → M → Prop)

structure NormalOrdinalClass : Prop where
  total : ∀ x, isOrdSet E x → ∃! y, F x y
  ord : ∀ x, isOrdSet E x → ∀ y, F x y → isOrdSet E y
  strict : ∀ x y, isOrdSet E y → E x y → ∀ a b, F x a → F y b → E a b
  continuous : ∀ x, isOrdSet E x → limitAt E x → ∀ y, F x y →
    (∀ t, E t x → ∀ z, F t z → E z y ∨ z = y) ∧
    ∀ b, isOrdSet E b → (∀ t, E t x → ∀ z, F t z → E z b ∨ z = b) →
      E y b ∨ y = b

end JointFoundations.FND02.Core

open JointFoundations.FND02.Core JointFoundations.FND02.Core.ClassRec
namespace Specs.JointFoundations.FND02

def normalFixedPoints_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  ∀ {k} (p : Rel k) (v : Fin k → M),
  let F := instanceRel E p v
  NormalOrdinalClass E F →
  (∀ x, isOrdSet E x → ∀ y, F x y → E x y ∨ x = y) ∧
  (∀ a, isOrdSet E a → ∃ x, isOrdSet E x ∧ E a x ∧ F x x) ∧
  ∀ A, (∃ x, E x A) → (∀ x, E x A → isOrdSet E x ∧ F x x) →
    ∃ u, isOrdSet E u ∧ (∀ t, E t u ↔ ∃ x, E x A ∧ E t x) ∧
      (∀ x, E x A → E x u ∨ x = u) ∧
      (∀ b, isOrdSet E b → (∀ x, E x A → E x b ∨ x = b) → E u b ∨ u = b) ∧ F u u

end Specs.JointFoundations.FND02

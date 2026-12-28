import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Rank
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C02_02

universe w
namespace JointFoundations.FND02.Core
open ClassRec OrdinalRec

def hierarchy {M : Type w} (E R V : M → M → Prop) :=
  Rank.ranks E R ∧
  (∀ a A, V a A → isOrdSet E a) ∧
  (∀ a, isOrdSet E a → ∃! A, V a A) ∧
  (∀ a A, V a A →
    Core.transSet E A ∧
    (Omega.voidSet E a → Omega.voidSet E A) ∧
    (∀ b B, V b B → Omega.nextSet E a b → ∀ x, E x B ↔ setIncl E x A) ∧
    (limitAt E a → ∀ x, E x A ↔ ∃ b, E b a ∧ ∃ B, V b B ∧ E x B) ∧
    (∀ b B, V b B → E a b → setIncl E A B) ∧
    (∀ x r, R x r → (E x A ↔ E r a))) ∧
  ∀ x, ∃ a A, V a A ∧ E x A
end JointFoundations.FND02.Core

open JointFoundations.FND02.Core JointFoundations.FND02.Core.ClassRec
namespace Specs.JointFoundations.FND02

def cumulativeHierarchy_type : Prop :=
  ∃ r q : Rel 0, ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
    modelsZF E → ∀ v : Fin 0 → M, hierarchy E (instanceRel E r v) (instanceRel E q v)

def collectionScheme_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  ∀ {k} (p : Rel k) (v : Fin k → M) (a : M),
    (∀ x, E x a → ∃ y, instanceRel E p v x y) →
    ∃ b, ∀ x, E x a → ∃ y, E y b ∧ instanceRel E p v x y

end Specs.JointFoundations.FND02

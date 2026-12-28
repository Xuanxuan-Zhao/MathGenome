import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.RankModel
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C03_05

universe w
open JointFoundations.FND02 JointFoundations.FND02.Core
namespace Specs.JointFoundations.FND02

def inaccessibleMahlo_type : Prop :=
  cumulativeHierarchy_type.{w} ∧ rankModel_type.{w} ∧ strongToWeak_type.{w} ∧
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  satisfies E choiceAx default → ∀ {α : Type} (v : α → M) (k : α),
  satisfies E (stronglyInaccessible k) v →
  ∃ c s r,
    (∀ d, E d c ↔ E d (v k) ∧
      satisfies E (infiniteCardinal (0 : Fin 1) ⊓ strongLimit 0) ![d]) ∧
    isClub E (v k) c ∧
    (∀ d, E d s ↔ E d (v k) ∧ satisfies E (stronglyInaccessible (0 : Fin 1)) ![d]) ∧
    (∀ d, E d r ↔ E d (v k) ∧ satisfies E (uncountableRegular (0 : Fin 1)) ![d]) ∧
    (isStationary E (v k) s ↔ isStationary E (v k) r) ∧
    (satisfies E (mahlo k) v ↔ isStationary E (v k) s) ∧
    (satisfies E (mahlo k) v → ∀ a, E a (v k) → ∃ d, E d s ∧ E a d)

end Specs.JointFoundations.FND02

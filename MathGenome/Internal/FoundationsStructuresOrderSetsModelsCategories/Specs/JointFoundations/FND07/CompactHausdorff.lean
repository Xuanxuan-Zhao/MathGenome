import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.CompactSubspace

universe w
open JointFoundations.FND02.Core JointFoundations.FND07.Topology
namespace Specs.JointFoundations.FND07

def compactIsClosed_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  ∀ X T K S, isHausdorff E X T → isSubspace E X T K S →
    isCompact E K S → isClosed E X T K

/-- Continuity includes the total graph and codomain conditions. Unique
preimages express bijectivity. The inverse is itself an internal graph. -/
def compactBijectionHomeomorphism_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  ∀ X T Y R f, isCompact E X T → isHausdorff E Y R →
    isContinuous E X T Y R f → (∀ y, E y Y → ∃! x, graphValue E f x y) →
    ∃ g, isContinuous E Y R X T g ∧ ∀ y x, graphValue E g y x ↔ graphValue E f x y

end Specs.JointFoundations.FND07

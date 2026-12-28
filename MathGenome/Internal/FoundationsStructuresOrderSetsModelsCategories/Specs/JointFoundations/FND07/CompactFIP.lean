import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.SetTopology

universe w
open JointFoundations.FND02.Core JointFoundations.FND07.Topology
namespace Specs.JointFoundations.FND07

def compact_iff_closed_fip_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
    ∀ X T, isTopology E X T →
      (isCompact E X T ↔ ∀ C, (∀ A, E A C → isClosed E X T A) →
        finiteIntersectionProperty E X C → ∃ x, commonPoint E X C x)

def continuous_iff_closed_preimages_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
    ∀ X T Y R f, isTopology E X T → isTopology E Y R → graphOn E f X →
      (∀ x y, graphValue E f x y → E y Y) →
      (isContinuous E X T Y R f ↔ ∀ V, isClosed E Y R V →
        ∃ U, isClosed E X T U ∧ preimage E X f V U)

end Specs.JointFoundations.FND07

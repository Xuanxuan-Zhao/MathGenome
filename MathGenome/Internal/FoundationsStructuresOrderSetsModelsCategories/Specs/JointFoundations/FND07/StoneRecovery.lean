import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.StoneData
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.CompactFIP

universe w
open JointFoundations.FND02.Core
open JointFoundations.FND07.Topology JointFoundations.FND07.Stone

namespace Specs.JointFoundations.FND07

/-- For any presentation of the clopens, their spectrum with the hat basis,
and the evaluation graph, the converse graph is an internal continuous inverse. -/
def stoneRecovery_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  ∀ X T, stoneSpace E X T →
  ∀ B z m j n, clopenAlgebra E X T B z m j n →
  ∀ S h D R e, spectrum E B z X m S → hats E B S h → isRange E h D →
    isBasis E S R D → evaluation E X B e →
    isContinuous E X T S R e ∧
    (∃ g, isContinuous E S R X T g ∧ ∀ F x, graphValue E g F x ↔ graphValue E e x F) ∧
    ∀ U V, graphValue E h U V →
      preimage E X e V U ∧ (∀ F, E F V ↔ ∃ x, E x U ∧ graphValue E e x F)

end Specs.JointFoundations.FND07

import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.StoneData
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.C04_03
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.CompactSubspace

universe w
open JointFoundations.FND02.Core JointFoundations.FND02.Core.Omega
open JointFoundations.FND07.Core JointFoundations.FND07.Topology
open JointFoundations.FND07.Cube JointFoundations.FND07.Stone

namespace Specs.JointFoundations.FND07

def spectrumStone_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  booleanPrimeIdealPrinciple E →
  ∀ B z o m j n, isBooleanAlgebra E B z o m j n →
  ∀ S h D T, spectrum E B z o m S → hats E B S h → isRange E h D →
  unionTopology E D T →
  stoneSpace E S T ∧ isBasis E S T D ∧ (∀ U, E U D → isClopen E S T U) ∧
  ∀ Y l r i s c, twoBoolean E Y l r i s c →
  ∃ X P C A R f g, cubeData E B Y X P C ∧ isCompact E X P ∧
    (∀ x, E x A ↔ booleanMap E B z o m j n Y l r i s c x) ∧
    isClosed E X P A ∧ isSubspace E X P A R ∧
    isContinuous E S T A R f ∧ isContinuous E A R S T g ∧
    (∀ F x, graphValue E f F x ↔ graphValue E g x F) ∧
    ∀ F x, graphValue E f F x → membershipTruthMap E B F l r x ∧
      ∀ a, E a F ↔ graphValue E x a r

end Specs.JointFoundations.FND07

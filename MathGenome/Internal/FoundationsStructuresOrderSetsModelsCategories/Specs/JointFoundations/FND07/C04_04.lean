import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.StoneConverse

universe w
open JointFoundations.FND02.Core JointFoundations.FND02.Core.Omega
open JointFoundations.FND07.Core JointFoundations.FND07.Topology
open JointFoundations.FND07.Stone
namespace Specs.JointFoundations.FND07

def stoneRepresentation_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  booleanPrimeIdealPrinciple E →
  ∀ B z o m j n, isBooleanAlgebra E B z o m j n →
  ∃ S h D T C e i s c, spectrum E B z o m S ∧ hats E B S h ∧
    isRange E h D ∧ unionTopology E D T ∧ stoneSpace E S T ∧
    isBasis E S T D ∧ (∀ U, E U D → isClopen E S T U) ∧
    clopenAlgebra E S T C e i s c ∧ booleanMap E B z o m j n C e S i s c h ∧
    (∀ a b U, E a B → E b B → graphValue E h a U → graphValue E h b U → a = b) ∧
    (∀ U, E U C → ∃ a, E a B ∧ graphValue E h a U) ∧
    (z = o → voidSet E S ∧ ∀ U, E U C ↔ U = e)

def representationImpliesBPI_type : Prop := stoneConverse_type.{w}

end Specs.JointFoundations.FND07

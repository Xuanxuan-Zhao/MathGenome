import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.Ultrafilter

universe w
open JointFoundations.FND02.Core JointFoundations.FND07.Core
namespace Specs.JointFoundations.FND02

def powersetExtension_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
    powerFilterExtension E → booleanFilterExtension E

def powersetValuation_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
    powerFilterExtension E →
    ∀ B z o m j n, isBooleanAlgebra E B z o m j n →
    ∀ F, properBoolFilter E B z o m F →
    ∃ T l h i s c f U, twoBoolean E T l h i s c ∧
      booleanMap E B z o m j n T l h i s c f ∧
      boolUltrafilter E B z o m U ∧ boolSubset E F U ∧
      ∀ x, E x U ↔ graphValue E f x h

end Specs.JointFoundations.FND02

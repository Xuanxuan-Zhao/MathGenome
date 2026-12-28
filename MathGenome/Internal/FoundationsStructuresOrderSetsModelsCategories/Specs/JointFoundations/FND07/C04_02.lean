import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.Ultrafilter

universe w
open JointFoundations.FND02.Core JointFoundations.FND07.Core
namespace Specs.JointFoundations.FND07

def ultrafilterCriteria_type : Prop := ultrafilterTests_type.{w}

def bpiEquivalences_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  let idealExtension := ∀ B z o m j n, isBooleanAlgebra E B z o m j n →
    ∀ I, properBoolIdeal E B z o m j I →
      ∃ J, primeBoolIdeal E B z o m j J ∧ boolSubset E I J
  (booleanPrimeIdealPrinciple E ↔ idealExtension) ∧
  (booleanPrimeIdealPrinciple E ↔ booleanFilterExtension E) ∧
  (idealExtension ↔ booleanFilterExtension E)

def booleanSeparation_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  booleanPrimeIdealPrinciple E →
  ∀ B z o m j n, isBooleanAlgebra E B z o m j n →
  ∀ a b, E a B → E b B → ¬ boolLE E m a b →
  ∀ T l h i s c, twoBoolean E T l h i s c →
    ∃ f, booleanMap E B z o m j n T l h i s c f ∧
      graphValue E f a h ∧ graphValue E f b l

end Specs.JointFoundations.FND07

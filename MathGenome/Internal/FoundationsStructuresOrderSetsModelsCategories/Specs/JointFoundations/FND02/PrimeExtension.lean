import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Filters

universe w
open JointFoundations.FND02.Core
namespace Specs.JointFoundations.FND02

def primeUltraComplements_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  ∀ B z o m j n, isBooleanAlgebra E B z o m j n →
    (∀ I, primeBoolIdeal E B z o m j I →
      ∃ U, boolUltrafilter E B z o m U ∧ ∀ x, E x U ↔ E x B ∧ ¬ E x I) ∧
    (∀ U, boolUltrafilter E B z o m U →
      ∃ I, primeBoolIdeal E B z o m j I ∧ ∀ x, E x I ↔ E x B ∧ ¬ E x U)

def bpiFilterExtension_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
    booleanPrimeIdealPrinciple E → booleanFilterExtension E

end Specs.JointFoundations.FND02

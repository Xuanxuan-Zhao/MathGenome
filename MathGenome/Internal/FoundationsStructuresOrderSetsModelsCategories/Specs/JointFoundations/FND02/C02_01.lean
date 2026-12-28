import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.OrdinalOrder
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C01_04

universe w
open JointFoundations.FND02.Core JointFoundations.FND02.Core.Recursion
open JointFoundations.FND02.Core.Collapse
namespace Specs.JointFoundations.FND02

/-- Relations are read on A, allowing even extraneous entries outside A × A. -/
def ordinalOrderType_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  modelsZF E → ∀ A r, minimalProperty E A r →
  (∀ x, E x A → ¬ graphValue E r x x) →
  (∀ x, E x A → ∀ y, E y A → x = y ∨ graphValue E r x y ∨ graphValue E r y x) →
  (∀ x, E x A → ∀ y, E y A → ∀ z, E z A →
    graphValue E r x y → graphValue E r y z → graphValue E r x z) →
  ∃ B f, isOrdSet E B ∧ setIso E A r B f ∧
    ∀ C g, isOrdSet E C → setIso E A r C g → C = B ∧ g = f

def noOrdinalSegmentIso_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  modelsZF E → ∀ A I f, isOrdSet E A → properInitial E I A →
  ¬ (graphOn E f A ∧ iso E (fun x => E x A) E (fun z => E z I) (graphValue E f))

def ordinalFacts_type : Prop :=
  ordinalRealize_type.{w} ∧ ordinalSegments_type.{w} ∧
  ordinalComparison_type.{w} ∧ ordinalFamily_type.{w}

end Specs.JointFoundations.FND02

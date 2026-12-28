import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.BooleanData

universe w
open JointFoundations.FND02.Core JointFoundations.FND07.Core
namespace Specs.JointFoundations.FND07

def existsTwoBoolean_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
    ∃ T l h i s c, twoBoolean E T l h i s c

def ultrafilterTests_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  ∀ B z o m j n, isBooleanAlgebra E B z o m j n →
  ∀ F, properBoolFilter E B z o m F →
  let U := boolUltrafilter E B z o m F
  (U ↔ primeBoolFilter E B z o m j F) ∧
  (U ↔ ∀ x y, E x B → graphValue E n x y → (E y F ↔ ¬ E x F)) ∧
  ∀ T l h i s c, twoBoolean E T l h i s c →
    (U ↔ ∃ f, booleanMap E B z o m j n T l h i s c f ∧
      ∀ x, E x F ↔ graphValue E f x h)

def ultrafilterCorrespondence_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  ∀ B z o m j n, isBooleanAlgebra E B z o m j n →
  ∀ T l h i s c, twoBoolean E T l h i s c →
  let R := fun F f => membershipTruthMap E B F l h f ∧
    ∀ x, E x F ↔ graphValue E f x h
  (∀ F, boolUltrafilter E B z o m F →
    ∃! f, booleanMap E B z o m j n T l h i s c f ∧ R F f) ∧
  (∀ f, booleanMap E B z o m j n T l h i s c f →
    ∃! F, boolUltrafilter E B z o m F ∧ R F f)

end Specs.JointFoundations.FND07

import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Giraud

open CategoryTheory
namespace Specs.JointFoundations.FND08

universe w u

/-- Giraud's characterization, with small sets and hom sets in universe w
and the objects of E in an independent ambient universe u. -/
def giraudCharacterization : Prop :=
  ∀ (E : Type u) [Category.{w} E],
    (IsGrothendieckTopos.{w} E ↔ GiraudReflective.{w} E) ∧
    (GiraudReflective.{w} E ↔ GiraudIntrinsic.{w} E)

end Specs.JointFoundations.FND08

import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.C03_02
import Mathlib.CategoryTheory.Limits.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Preserves.Basic
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic

open CategoryTheory CategoryTheory.Limits
namespace Specs.JointFoundations.FND08
universe w v u v' u'

def WeaklyInitialFamilyType :=
  ∀ {C : Type u} [Category.{v} C] {ι : Type w}, (ι → C) → Prop

abbrev WeaklyInitialFamily {C : Type u} [Category.{v} C] {ι : Type w} (B : ι → C) : Prop :=
  ∀ X : C, ∃ i, Nonempty (B i ⟶ X)

def initialOfWeaklyInitialFamily : Prop :=
  ∀ {C : Type u} [Category.{v} C] [LocallySmall.{w} C] [HasLimitsOfSize.{w,w} C]
    {ι : Type w} (B : ι → C), WeaklyInitialFamily B → HasInitial C

def leftAdjointOfSolutionFamilies : Prop :=
  ∀ {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    [LocallySmall.{w} C] [LocallySmall.{w} D] [HasLimitsOfSize.{w,w} C]
    (G : C ⥤ D) [PreservesLimitsOfSize.{w,w} G],
    (∀ d : D, ∃ (ι : Type w) (B : ι → StructuredArrow d G), WeaklyInitialFamily B) →
      ∃ F : D ⥤ C, Nonempty (F ⊣ G)

end Specs.JointFoundations.FND08

import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Sites
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.C03_01
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Cones
import Mathlib.CategoryTheory.Limits.Preserves.Finite

open CategoryTheory CategoryTheory.Limits

namespace Specs.JointFoundations.FND08

def IsGrothendieckToposType.{v,u} :=
  ∀ (E : Type u) [Category.{v} E], Prop

/-- The site and the sets of sections are small in universe w. -/
def IsGrothendieckTopos.{w,v,u} (E : Type u) [Category.{v} E] : Prop :=
  ∃ (C : Type w) (_ : SmallCategory C) (J : GrothendieckTopology C),
    Nonempty (E ≌ SetSheaves.{w,w,w} J)

universe v v' u u'

def GeometricMorphismType :=
  ∀ (E : Type u) [Category.{v} E] (F : Type u') [Category.{v'} F],
    Type (max u u' v v')

/-- A morphism E → F, retaining both functors and the adjunction data. -/
abbrev GeometricMorphism (E : Type u) [Category.{v} E] (F : Type u') [Category.{v'} F] :=
  Σ (inverseImage : F ⥤ E) (directImage : E ⥤ F),
    { _a : inverseImage ⊣ directImage // PreservesFiniteLimits inverseImage }

end Specs.JointFoundations.FND08

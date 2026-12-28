import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Topoi
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.Sites

open CategoryTheory CategoryTheory.Limits

namespace JointFoundations.FND08

/-- FND08-C06-05. The universe w fixes the meaning of small for both the
site and its sets of sections, independently of the presentation of E. -/
def IsGrothendieckTopos.{w,v,u} (E : Type u) [Category.{v} E] : Prop :=
  ∃ (C : Type w) (_ : SmallCategory C) (J : GrothendieckTopology C),
    Nonempty (E ≌ SetSheaves.{w,w,w} J)

universe v v' u u'

/-- The inverse image goes from F to E and is left adjoint to direct image. -/
abbrev GeometricMorphism (E : Type u) [Category.{v} E] (F : Type u') [Category.{v'} F] :=
  Σ (inverseImage : F ⥤ E) (directImage : E ⥤ F),
    { _a : inverseImage ⊣ directImage // PreservesFiniteLimits inverseImage }

end JointFoundations.FND08

import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.ExactCohomology
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

open CategoryTheory CategoryTheory.Limits DerivedCategory

namespace Specs.JointFoundations.FND08.C05_04

universe v u v' u' v'' u''

attribute [local instance] HasDerivedCategory.standard

def derivedExact : Prop :=
  ∀ {A : Type u} [Category.{v} A] [Abelian A]
    {B : Type u'} [Category.{v'} B] [Abelian B]
    (F : A ⥤ B) [F.Additive] (h : IsExactFunctor F),
    letI : F.PreservesHomology := ⟨h.1, h.2⟩
    letI := F.preservesFiniteLimits_of_preservesHomology
    letI := F.preservesFiniteColimits_of_preservesHomology
    Nonempty (Q ⋙ F.mapDerivedCategory ≅ F.mapHomologicalComplex (.up ℤ) ⋙ Q) ∧
    Nonempty (Qh ⋙ F.mapDerivedCategory ≅ F.mapHomotopyCategory (.up ℤ) ⋙ Qh) ∧
    ∀ n : ℤ, Nonempty (F.mapDerivedCategory ⋙ homologyFunctor B n ≅
      homologyFunctor A n ⋙ F)

/-- The comparison is uniquely specified on the localized complexes. -/
def derivedId : Prop :=
  ∀ (A : Type u) [Category.{v} A] [Abelian A],
    ∃! e : (𝟭 A).mapDerivedCategory ≅ 𝟭 (DerivedCategory A),
      ∀ X : Cochains A, e.hom.app (Q.obj X) =
        (𝟭 A).mapDerivedCategoryFactors.hom.app X ≫
          Q.map ((Functor.mapHomologicalComplexIdIso A (.up ℤ)).hom.app X)

def derivedComp : Prop :=
  ∀ {A : Type u} [Category.{v} A] [Abelian A]
    {B : Type u'} [Category.{v'} B] [Abelian B]
    {C : Type u''} [Category.{v''} C] [Abelian C]
    (F : A ⥤ B) [F.Additive] (G : B ⥤ C) [G.Additive]
    (h : IsExactFunctor F) (k : IsExactFunctor G),
    letI : F.PreservesHomology := ⟨h.1, h.2⟩
    letI := F.preservesFiniteLimits_of_preservesHomology
    letI := F.preservesFiniteColimits_of_preservesHomology
    letI : G.PreservesHomology := ⟨k.1, k.2⟩
    letI := G.preservesFiniteLimits_of_preservesHomology
    letI := G.preservesFiniteColimits_of_preservesHomology
    ∃! e : F.mapDerivedCategory ⋙ G.mapDerivedCategory ≅ (F ⋙ G).mapDerivedCategory,
      ∀ X : Cochains A, e.hom.app (Q.obj X) =
        G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app X) ≫
        G.mapDerivedCategoryFactors.hom.app ((F.mapHomologicalComplex _).obj X) ≫
        Q.map ((Functor.mapHomologicalComplexCompIso
          (Iso.refl (F ⋙ G)) (.up ℤ)).hom.app X) ≫
        (F ⋙ G).mapDerivedCategoryFactors.inv.app X

end Specs.JointFoundations.FND08.C05_04

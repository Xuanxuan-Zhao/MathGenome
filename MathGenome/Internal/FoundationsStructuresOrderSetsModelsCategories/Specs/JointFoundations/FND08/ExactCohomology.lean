import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Complexes
import Mathlib.Algebra.Homology.Localization
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.AbelianImages

open CategoryTheory CategoryTheory.Limits

namespace Specs.JointFoundations.FND08

universe v u v' u'

/-- The boundary comparison respects both legs of the image factorization. -/
def exactBoundariesType : Prop :=
  ∀ {A : Type u} [Category.{v} A] [Abelian A]
    {B : Type u'} [Category.{v'} B] [Abelian B] (F : A ⥤ B) [F.Additive],
    IsExactFunctor F → ∀ (X : Cochains A) (n : ℤ),
    let d := X.d (n - 1) n
    ∃ b : F.obj (Abelian.image d) ≅ Abelian.image (F.map d),
      b.hom ≫ Abelian.image.ι (F.map d) = F.map (Abelian.image.ι d) ∧
      F.map (Abelian.factorThruImage d) ≫ b.hom = Abelian.factorThruImage (F.map d)

/-- The components are the kernel and induced cokernel comparisons of
the three-term complex at n. -/
def exactCohomologyType : Prop :=
  ∀ {A : Type u} [Category.{v} A] [Abelian A]
    {B : Type u'} [Category.{v'} B] [Abelian B] (F : A ⥤ B) [F.Additive]
    (h : IsExactFunctor F) (n : ℤ),
    letI : F.PreservesHomology := ⟨h.1, h.2⟩
    let c := ComplexShape.up ℤ
    let T := F.mapHomologicalComplex c
    ∃ z : T ⋙ HomologicalComplex.cyclesFunctor B c n ≅
        HomologicalComplex.cyclesFunctor A c n ⋙ F,
    ∃ e : T ⋙ cohomology B n ≅ cohomology A n ⋙ F,
      ∀ X : Cochains A, z.app X = (X.sc n).mapCyclesIso F ∧
        e.app X = (X.sc n).mapHomologyIso F

def exactQuasiIsoType : Prop :=
  ∀ {A : Type u} [Category.{v} A] [Abelian A]
    {B : Type u'} [Category.{v'} B] [Abelian B] (F : A ⥤ B) [F.Additive],
    IsExactFunctor F →
    let c := ComplexShape.up ℤ
    (∀ {X Y : Cochains A} (f : X ⟶ Y), IsQuasiIsomorphism f →
      IsQuasiIsomorphism ((F.mapHomologicalComplex c).map f)) ∧
    (∀ {X Y : CochainHomotopyCategory A} (f : X ⟶ Y),
      HomotopyCategory.quasiIso A c f →
      HomotopyCategory.quasiIso B c ((F.mapHomotopyCategory c).map f))

end Specs.JointFoundations.FND08

import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Additive
import Mathlib.Algebra.Homology.HomotopyCategory
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Abelian

open CategoryTheory CategoryTheory.Limits

namespace Specs.JointFoundations.FND08

universe v u

noncomputable section

def CochainsType :=
  ∀ (A : Type u) [Category.{v} A] [Preadditive A],
    Type (max u v)

abbrev Cochains (A : Type u) [Category.{v} A] [Preadditive A] :
    Type (max u v) :=
  CochainComplex A ℤ

def CochainMapType :=
  ∀ (A : Type u) [Category.{v} A] [Preadditive A] (X Y : CochainComplex A ℤ),
    Type v

abbrev CochainMap (A : Type u) [Category.{v} A] [Preadditive A] (X Y : CochainComplex A ℤ) :
    Type v :=
  X ⟶ Y

def CochainHomotopyType :=
  ∀ {A : Type u} [Category.{v} A] [Preadditive A] {X Y : CochainComplex A ℤ} (f g : X ⟶ Y),
    Type v

abbrev CochainHomotopy {A : Type u} [Category.{v} A] [Preadditive A] {X Y : CochainComplex A ℤ} (f g : X ⟶ Y) :
    Type v :=
  Homotopy f g

def CochainHomotopyCategoryType :=
  ∀ (A : Type u) [Category.{v} A] [Preadditive A],
    Type (max u v)

abbrev CochainHomotopyCategory (A : Type u) [Category.{v} A] [Preadditive A] :
    Type (max u v) :=
  HomotopyCategory A (ComplexShape.up ℤ)

def cochainQuotientType :=
  ∀ (A : Type u) [Category.{v} A] [Preadditive A],
    CochainComplex A ℤ ⥤ HomotopyCategory A (ComplexShape.up ℤ)

abbrev cochainQuotient (A : Type u) [Category.{v} A] [Preadditive A] :
    CochainComplex A ℤ ⥤ HomotopyCategory A (ComplexShape.up ℤ) :=
  HomotopyCategory.quotient A (ComplexShape.up ℤ)

def cohomologyType :=
  ∀ (A : Type u) [Category.{v} A] [Abelian A] (n : ℤ),
    CochainComplex A ℤ ⥤ A

abbrev cohomology (A : Type u) [Category.{v} A] [Abelian A] (n : ℤ) :
    CochainComplex A ℤ ⥤ A :=
  HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) n

def homotopyCohomologyType :=
  ∀ (A : Type u) [Category.{v} A] [Abelian A] (n : ℤ),
    HomotopyCategory A (ComplexShape.up ℤ) ⥤ A

abbrev homotopyCohomology (A : Type u) [Category.{v} A] [Abelian A] (n : ℤ) :
    HomotopyCategory A (ComplexShape.up ℤ) ⥤ A :=
  HomotopyCategory.homologyFunctor A (ComplexShape.up ℤ) n

def IsQuasiIsomorphismType :=
  ∀ {A : Type u} [Category.{v} A] [Abelian A] {X Y : CochainComplex A ℤ} (f : X ⟶ Y),
    Prop

abbrev IsQuasiIsomorphism {A : Type u} [Category.{v} A] [Abelian A] {X Y : CochainComplex A ℤ} (f : X ⟶ Y) :
    Prop :=
  QuasiIso f

def cochainQuotient_map_eq_iffType :=
  ∀ {A : Type u} [Category.{v} A] [Preadditive A] {X Y : CochainComplex A ℤ} (f g : X ⟶ Y),
    (cochainQuotient A).map f = (cochainQuotient A).map g ↔
      Nonempty (CochainHomotopy (f - g) 0)

def cohomologyPresentationType :=
  ∀ (A : Type u) [Category.{v} A] [Abelian A] (X : CochainComplex A ℤ) (n : ℤ),
    Nonempty (IsLimit (KernelFork.ofι (X.iCycles n) (X.iCycles_d n (n + 1)))) ∧
    X.toCycles (n - 1) n ≫ X.iCycles n = X.d (n - 1) n ∧
    Nonempty (IsColimit (CokernelCofork.ofπ (X.homologyπ n)
      (X.toCycles_comp_homologyπ (n - 1) n))) ∧
    (cohomology A n).obj X = X.homology n

def isQuasiIsomorphism_iffType :=
  ∀ {A : Type u} [Category.{v} A] [Abelian A] {X Y : CochainComplex A ℤ} (f : X ⟶ Y),
    IsQuasiIsomorphism f ↔ ∀ n : ℤ, IsIso ((cohomology A n).map f)

end

end Specs.JointFoundations.FND08

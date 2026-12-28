import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Complexes
import Mathlib.Algebra.Homology.DerivedCategory.Fractions

open CategoryTheory CategoryTheory.Limits DerivedCategory
namespace Specs.JointFoundations.FND08.C05_03

universe v u

attribute [local instance] HasDerivedCategory.standard

def quasiIsomorphisms : Prop :=
  ∀ (A : Type u) [Category.{v} A] [Abelian A],
    (∀ {X Y : Cochains A} (f : X ⟶ Y),
      (HomologicalComplex.quasiIso A (ComplexShape.up ℤ) f ↔ IsQuasiIsomorphism f) ∧
      (IsQuasiIsomorphism f ↔ ∀ n : ℤ, IsIso ((cohomology A n).map f)) ∧
      (HomotopyCategory.quasiIso A (ComplexShape.up ℤ) ((cochainQuotient A).map f) ↔
        IsQuasiIsomorphism f)) ∧
    (∀ {X Y : CochainHomotopyCategory A} (f : X ⟶ Y),
      HomotopyCategory.quasiIso A (ComplexShape.up ℤ) f ↔
        ∀ n : ℤ, IsIso ((homotopyCohomology A n).map f))

def localizations : Prop :=
  ∀ (A : Type u) [Category.{v} A] [Abelian A],
    (Qh (C := A)).IsLocalization (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) ∧
    (Q (C := A)).IsLocalization (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)) ∧
    Nonempty (cochainQuotient A ⋙ Qh ≅ Q)

def roofs : Prop :=
  ∀ (A : Type u) [Category.{v} A] [Abelian A],
    let W := HomotopyCategory.quasiIso A (ComplexShape.up ℤ)
    let L := Qh (C := A)
    let h := Localization.inverts L W
    ∀ X Y : CochainHomotopyCategory A,
      (∀ f : L.obj X ⟶ L.obj Y, ∃ r : W.LeftFraction X Y, f = r.map L h) ∧
      (∀ r s : W.LeftFraction X Y, r.map L h = s.map L h ↔
        MorphismProperty.LeftFractionRel r s) ∧
      (∀ f : L.obj X ⟶ L.obj Y, ∃ r : W.RightFraction X Y, f = r.map L h) ∧
      (∀ r s : W.RightFraction X Y, r.map L h = s.map L h ↔
        MorphismProperty.RightFractionRel r s)

def verdierQuotient : Prop :=
  ∀ (A : Type u) [Category.{v} A] [Abelian A],
    let S := HomotopyCategory.subcategoryAcyclic A
    (∀ X : CochainHomotopyCategory A, S X ↔
      ∀ n : ℤ, IsZero ((homotopyCohomology A n).obj X)) ∧
    S.IsTriangulated ∧
    HomotopyCategory.quasiIso A (ComplexShape.up ℤ) = S.trW ∧
    (Qh (C := A)).IsLocalization S.trW ∧ (Qh (C := A)).IsTriangulated

end Specs.JointFoundations.FND08.C05_03

import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DgCotangent
import MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Affine.SquareZeroHomotopy

open CategoryTheory Opposite DerivedFormalization.Affine
open Specs.GeoVolumeTwo.DgModels Specs.GeoVolumeTwo.DgCotangent
open Specs.DerivedFormalization.Affine.CotangentComplex (Model Lift ComparisonSystem oneObject)
open Specs.DerivedFormalization.Affine.SquareZeroMaps
open Specs.DerivedFormalization.Affine.SquareZeroHomotopy
open Specs.DerivedFormalization.DG.HomComplex (gradedHom homComplex)
open Specs.DerivedFormalization.DG.Derived (HomotopyCategoryLaws homotopyCategory)
open Specs.DerivedFormalization.DG.DerivedKProjective (derivedCategoryInstance)

universe u v

namespace Specs.GeoVolumeTwo.DgSquareZero
noncomputable section

variable {k : Type u} [Field k] [CharZero k] {A B : CDGA.{u,v} k} {b : A ⟶ B}

open private squareZeroExtension from
  MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Affine.SquareZeroMaps

abbrev splitType := ∀ {k : Type u} [Field k] [CharZero k] {B : CDGA.{u,v} k}
  (M : B.Module), Extension M

abbrev splitExtension : splitType.{u,v} := fun {_} _ _ {_} M => squareZeroExtension M

abbrev pathModule (M : B.Module) := PolynomialPath.modulePathModel M

abbrev Lifts (R : Model b) (M : B.Module) :=
  Maps R (splitExtension M).projection (splitExtension M).zeroSection

abbrev Paths (M : B.Module) :=
  PathTarget (splitExtension M) (pathModule M) (splitExtension (pathModule M).obj)

def nonpositive : Prop :=
  ∀ {k : Type u} [Field k] [CharZero k] {B : CDGA.{u,v} k}
    (M : B.Module), IsNonpositive M → (splitExtension M).algebra.IsNonpositive

def pathCriterion : Prop :=
  ∀ {k : Type u} [Field k] [CharZero k] {A B : CDGA.{u,v} k} {b : A ⟶ B}
    (R : Model b) (M : B.Module), IsNonpositive M →
    ∃ (P : Paths M) (E : CycleComparison R (signedTensor k) (splitExtension M)),
      ∀ f₀ f₁ : Lifts R M, PolynomiallyHomotopic P f₀ f₁ ↔
        ∃ h : gradedHom (R.module (signedTensor k)) M (-1),
          (homComplex (R.module (signedTensor k)) M).d (-1) 0 h =
            (E.equiv f₁).val - (E.equiv f₀).val

def tangent : Prop :=
  ∀ {k : Type u} [Field k] [CharZero k] {A B : CDGA.{u,v} k} {b : A ⟶ B}
    (R : Model b),
    let h := laws B
    letI : Fact (HomotopyCategoryLaws (oneObject B)) := ⟨h⟩
    letI := homotopyCategory (oneObject B) h
    letI := derivedCategoryInstance (oneObject B) h
    let L := R.module (signedTensor k)
    Specs.DerivedFormalization.DG.KProjective.isKProjective L ∧
    ∃ (F : HomRealization B h) (C : CohomologyRealization B h 0),
      let V (M : B.Module) :=
        C.functor.obj (F.onDerived.obj (op ((Q B h).obj L), (Q B h).obj M))
      ∃ (P : ∀ M : B.Module, IsNonpositive M → Paths M)
        (E : ∀ M : B.Module, IsNonpositive M → CycleComparison R (signedTensor k) (splitExtension M))
        (e : ∀ M : B.Module, V M ≅ (homComplex L M).homology 0)
        (q : ∀ (M : B.Module) (hm : IsNonpositive M),
          Quot (PolynomiallyHomotopic (R := R) (P M hm)) ≃ V M),
        (∀ (M : B.Module) (hm : IsNonpositive M) (f : Lifts R M),
          (e M).hom (q M hm (Quot.mk _ f)) = cohomologyClass ((E M hm).equiv f)) ∧
        ∀ {M N : B.Module} (hm : IsNonpositive M) (hn : IsNonpositive N) (g : M ⟶ N),
          ∃ G : CoefficientMap (splitExtension M) (splitExtension N) g,
            ∀ f : Lifts R M,
              C.functor.map (derivedPost F L g) (q M hm (Quot.mk _ f)) =
                q N hn (Quot.mk _ (G.postcompose f))

def pull {R S : Model b} (g : Lift R S) {M : B.Module} (f : Lifts S M) : Lifts R M :=
  ⟨underlying g.hom ≫ f.val,
    by rw [Category.assoc, f.property.1]; exact g.augmentation_comm,
    by rw [← Category.assoc, show underlying R.base ≫ underlying g.hom = underlying S.base
          from g.base_comm]; exact f.property.2⟩

/-- One equivalence on the computing H⁰ groups works for every comparison lift.
The strict cycle formula identifies the action with that of the cotangent map. -/
def resolutionChange : Prop :=
  ∀ {k : Type u} [Field k] [CharZero k] {A B : CDGA.{u,v} k} {b : A ⟶ B}
    (C : ComparisonSystem (signedTensor k) b (laws B)) (R S : Model b) (M : B.Module)
    (E : CycleComparison R (signedTensor k) (splitExtension M))
    (D : CycleComparison S (signedTensor k) (splitExtension M)),
    ∃ e : (homComplex (S.module (signedTensor k)) M).homology 0 ≃
        (homComplex (R.module (signedTensor k)) M).homology 0,
      ∀ (g : Lift R S) (f : Lifts S M),
        DerivedFormalization.RightDGModule.strictMap (E.equiv (pull g f)) =
          C.map g ≫ DerivedFormalization.RightDGModule.strictMap (D.equiv f) ∧
        e (cohomologyClass (D.equiv f)) = cohomologyClass (E.equiv (pull g f))

end
end Specs.GeoVolumeTwo.DgSquareZero

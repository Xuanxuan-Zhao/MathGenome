import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DgResolution
import MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Affine.CotangentComplex

open CategoryTheory DerivedFormalization.Affine
open Specs.DerivedFormalization.Affine.CotangentComplex
open Specs.GeoVolumeTwo.DgModels

universe u v

namespace Specs.GeoVolumeTwo.DgCotangent

noncomputable section

variable {k : Type u} [Field k] [CharZero k] {A B : CDGA.{u,v} k} {f : A ⟶ B}

abbrev differentialsType := ∀ {k : Type u} [Field k] [CharZero k]
  {A P : CDGA.{u,v} k} (a : A ⟶ P),
  Kahler.DifferentialModel (a : A.toCommDGAlgebra ⟶ P.toCommDGAlgebra)

abbrev differentials : differentialsType.{u,v} := fun {_} _ _ {_ _} a => Kahler.model a

abbrev modelType := ∀ {k : Type u} [Field k] [CharZero k]
  {A B : CDGA.{u,v} k} {f : A ⟶ B}, SemifreeResolution f → Model f

abbrev model : modelType.{u,v} := fun {_} _ _ {_ _ _} R =>
  ⟨⟨R.obj, R.base, R.augmentation, R.commutes, R.semifree, R.surjective, R.quasiIso⟩,
    differentials R.base⟩

abbrev cotangentType := ∀ {k : Type u} [Field k] [CharZero k]
  {A B : CDGA.{u,v} k} {f : A ⟶ B}, SemifreeResolution f → B.Module

abbrev cotangent : cotangentType.{u,v} := fun {k} _ _ {_ _ _} R =>
  (model R).module (signedTensor k)

def basis : Prop := SemifreeDifferentials.SemifreeBasis.{u,v} ∧
  SemifreeDifferentials.SemifreeAfterBaseChange.{u,v}

def semifree : Prop :=
  ∀ {k : Type u} [Field k] [CharZero k] {A P : CDGA.{u,v} k} (a : A ⟶ P),
    SemifreeExtension a →
    DerivedFormalization.RightDGModule.IsSemiFree (differentials a).module ∧
    ∀ {C : CommDGAlgebra.{u,v} k} (g : P.toCommDGAlgebra ⟶ C),
      DerivedFormalization.RightDGModule.IsSemiFree
        (((signedTensor k).baseChange g).obj (differentials a).module)

abbrev laws (B : CDGA.{u,v} k) :
    Specs.DerivedFormalization.DG.Derived.HomotopyCategoryLaws (oneObject B) :=
  ⟨DerivedFormalization.RightDGModule.instCategoryK _, rfl⟩

def comparison : Prop :=
  ∀ {k : Type u} [Field k] [CharZero k] {A B : CDGA.{u,v} k} (f : A ⟶ B),
    Nonempty (ComparisonSystem (signedTensor k) f (laws B))

def coherence : Prop :=
  ∀ {k : Type u} [Field k] [CharZero k] {A B : CDGA.{u,v} k} {f : A ⟶ B}
    (C : ComparisonSystem (signedTensor k) f (laws B)),
    letI := Specs.DerivedFormalization.DG.DerivedKProjective.derivedCategoryInstance
      (oneObject B) (laws B)
    (∀ (R S : Model f) (g : Lift R S),
      (C.derivedIso R S).hom = localizedComparison (laws B) (C.map g)) ∧
    (∀ R : Model f, (C.derivedIso R R).hom = 𝟙 _) ∧
    (∀ R S U : Model f, (C.derivedIso R S).hom ≫ (C.derivedIso S U).hom =
      (C.derivedIso R U).hom)

end
end Specs.GeoVolumeTwo.DgCotangent

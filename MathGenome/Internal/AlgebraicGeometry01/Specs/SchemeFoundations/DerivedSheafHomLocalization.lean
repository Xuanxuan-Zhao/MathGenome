import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.DerivedSheafHomLocalizedModels
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.DerivedSheafHomCochainConeTriangles

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open CategoryTheory.Pretriangulated CategoryTheory.Pretriangulated.Opposite
open Specs.SchemeFoundations.DerivedSheafHomCochains

universe u

namespace Specs.SchemeFoundations.DerivedSheafHomLocalization

attribute [local instance] HasDerivedCategory.standard

export Specs.SchemeFoundations.DerivedSheafHomLocalizedModels
  (DC injectivePlus InjectiveComplex boundedQ injectiveQ unitBounded modelPlus
    onOpenDerived restrictBounded restrictPlus restrictBoundedComplex restrictInjectiveComplex
    boundedShift injectiveShift ShiftedMorphisms SectionModel LocalizedModel OpenComparison
    UnitComparison)

export Specs.SchemeFoundations.DerivedSheafHomCochainConeTriangles
  (firstConeImage secondConeImage ConeTriangles)

def shiftedMorphismsType : Prop :=
  DerivedSheafHomLocalizedModels.shiftedMorphismsType.{u}

def quasiIsoOfSectionsType : Prop :=
  DerivedSheafHomLocalizedModels.quasiIsoOfSectionsType.{u}

def sourceComparisonType : Prop :=
  DerivedSheafHomLocalizedModels.sourceComparisonType.{u}

def localizationType : Prop :=
  DerivedSheafHomLocalizedModels.localizationType.{u}

/-- The coherent shifts and the corresponding distinguished-triangle comparisons. -/
structure TriangulatedComparisons {H : InternalMaps.{u}} {S : SignedModel H}
    (D : LocalizedModel S) (sh : ShiftComparisons S) where
  firstShift {X : Scheme.{u}} (M : DerivedCategory.Plus X.Modules) :
    (D.first M).CommShift ℤ
  firstTriangles {X : Scheme.{u}} (M : DerivedCategory.Plus X.Modules) :
    letI := firstShift M
    (D.first M).IsTriangulated
  secondShift {X : Scheme.{u}} (G : DerivedCategory.Bounded X.Modules) :
    (D.second G).CommShift ℤ
  secondTriangles {X : Scheme.{u}} (G : DerivedCategory.Bounded X.Modules) :
    letI := secondShift G
    (D.second G).IsTriangulated
  firstOnRepresentatives {X : Scheme.{u}} (A : BoundedComplex X) (I : InjectiveComplex X)
      (a : ℤ) :
    let G := (boundedQ X).obj A
    let M := (injectiveQ X).obj I
    letI := firstShift M
    let F := D.first M
    let eA : (boundedQ X).obj (boundedShift A a) ≅ G⟦a⟧ :=
      DerivedCategory.Bounded.ι.preimageIso
        ((DerivedCategory.Q.commShiftIso a).app A.obj ≪≫
          ((DerivedCategory.Bounded.ι.commShiftIso a).app G).symm)
    let eOp := (Pretriangulated.shiftFunctorOpIso _ (-a) a (by omega)).app (op G)
    DerivedCategory.Plus.ι.mapIso
      ((F.commShiftIso (-a)).symm.app (op G) ≪≫ F.mapIso (eOp ≪≫ Iso.op eA)) ≪≫
      D.realize (boundedShift A a) I =
    (DerivedCategory.Plus.ι.commShiftIso (-a)).app (F.obj (op G)) ≪≫
      (shiftFunctor (DC X) (-a)).mapIso (D.realize A I) ≪≫
      ((DerivedCategory.Q.commShiftIso (-a)).app (totalObj S A.obj I.obj)).symm ≪≫
      DerivedCategory.Q.mapIso (sh.left A.obj I.obj a)
  secondOnRepresentatives {X : Scheme.{u}} (A : BoundedComplex X) (I : InjectiveComplex X)
      (a : ℤ) :
    let G := (boundedQ X).obj A
    let M := (injectiveQ X).obj I
    letI := secondShift G
    let F := D.second G
    let eI : (injectiveQ X).obj (injectiveShift I a) ≅ M⟦a⟧ :=
      DerivedCategory.Plus.ι.preimageIso
        ((DerivedCategory.Plus.QCompιIso X.Modules).app
            ⟨(injectiveShift I a).obj, (injectiveShift I a).property.1⟩ ≪≫
          (DerivedCategory.Q.commShiftIso a).app I.obj ≪≫
          (shiftFunctor (DC X) a).mapIso
            (((DerivedCategory.Plus.QCompιIso X.Modules).app ⟨I.obj, I.property.1⟩).symm) ≪≫
          ((DerivedCategory.Plus.ι.commShiftIso a).app M).symm)
    DerivedCategory.Plus.ι.mapIso
      ((F.commShiftIso a).symm.app M ≪≫ F.mapIso eI.symm) ≪≫
      D.realize A (injectiveShift I a) =
    (DerivedCategory.Plus.ι.commShiftIso a).app (F.obj M) ≪≫
      (shiftFunctor (DC X) a).mapIso (D.realize A I) ≪≫
      ((DerivedCategory.Q.commShiftIso a).app (totalObj S A.obj I.obj)).symm ≪≫
      DerivedCategory.Q.mapIso (sh.right A.obj I.obj a)

/-- All comparisons are on a single localized signed Hom model. -/
def constructionType : Prop :=
  ∀ {H : InternalMaps.{u}} (S : SignedModel H) (sh : ShiftComparisons S)
    (cone : ConeComparisons S) (ev : DerivedSheafHomCochains.UnitComparison S),
    Nonempty (Σ D : LocalizedModel S, OpenComparison D ×
      TriangulatedComparisons D sh × ConeTriangles sh cone × UnitComparison D ev)

end Specs.SchemeFoundations.DerivedSheafHomLocalization

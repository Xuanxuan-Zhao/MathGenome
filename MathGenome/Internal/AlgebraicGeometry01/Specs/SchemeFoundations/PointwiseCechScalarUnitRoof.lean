import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProperPerfectCohomologyModel
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.LocalMinimalFreeComplex

noncomputable section

open AlgebraicGeometry CategoryTheory HomologicalComplex
open LinearAlgebraicGroups.Specs.OrderedCechComparison (sectionsFunctor pushforwardSectionsIso)
open AdvancedHomologicalAlgebra.CechToCohomology (intUnit_isIso)
open _root_.Specs.SchemeFoundations.DerivedSchemeSections (stalkLocalization)
open _root_.Specs.SchemeFoundations.HigherImageBaseChangeMap
open _root_.Specs.SchemeFoundations.ProperPerfectCohomologyModel
open _root_.SchemeFoundations.LocalMinimalFreeComplex (comparison)

universe u

namespace Specs.SchemeFoundations.PointwiseCechScalarUnitRoof

attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false

/-- Identify derived sections with the localized complex of sections of the
chosen injective resolution, using the augmentation and the derived functor unit. -/
def modelIdentification {C D : Type*} [Category* C] [Abelian C] [EnoughInjectives C]
    [Category* D] [Abelian D] (F : C ⥤ D) [F.Additive] {M : C} (I : Model M) :
    F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor C 0).obj M) ≅
      DerivedCategory.Plus.Q.obj (F.mapCochainComplexPlus.obj I.complex) := by
  haveI : IsIso (DerivedCategory.Plus.Q.map I.augmentation) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso C) _ I.quasiIso
  haveI := intUnit_isIso F I.complex I.injective
  exact F.rightDerivedFunctorPlus.mapIso
    ((stalkLocalization C).app M ≪≫ asIso (DerivedCategory.Plus.Q.map I.augmentation)) ≪≫
    (asIso (F.rightDerivedFunctorPlusUnit.app I.complex)).symm

/-- Express a derived morphism on the ordinary cohomology of its two cochain models. -/
def homologyOnModels {C : Type*} [Category* C] [Abelian C] [EnoughInjectives C]
    {I J : CochainComplex.Plus C} (f : DerivedCategory.Plus.Q.obj I ⟶
      DerivedCategory.Plus.Q.obj J) (n : ℤ) :
    I.obj.homology n ⟶ J.obj.homology n :=
  (localizedHomology C n).inv.app I ≫ (DerivedCategory.Plus.homologyFunctor C n).map f ≫
    (localizedHomology C n).hom.app J

/-- The scalar mate of the canonical Čech tensor comparison agrees with the
pullback unit on the common injective roof after composing with its resolution leg. -/
def CechHomologyOnInjectiveRoof : Prop :=
  ∀ {A B : CommRingCat.{u}} {X : Scheme.{u}}
    (φ : A ⟶ B) (p : X ⟶ Spec A) {J₀ : Type u} [LinearOrder J₀]
    (U : J₀ → X.Opens) (F : X.Modules) (T : BaseExtension p φ)
    (r : CechModelIso p U F) (s : CechModelIso T.structureMap (T.cover U) (T.coefficient F)),
    CechModelsComputeUnit φ p U F T r s →
    ∀ {c : (extendComplex φ).obj (groundCech p U F).obj ⟶
      (groundCech T.structureMap (T.cover U) (T.coefficient F)).obj},
    IsCechTensorComparison φ p T.structureMap T.projection T.cartesian.w U
      (F := F) (G := T.coefficient F)
      ((Scheme.Modules.pullbackPushforwardAdjunction T.projection).unit.app F) c →
    ∀ (I : Model F) (J : Model (T.coefficient F)) (W : UnitModel T.projection F I J)
      (n : ℤ),
    let E := sectionsFunctor (Over.mk p)
    let H := sectionsFunctor (Over.mk T.structureMap)
    let R := restriction φ
    let e := pushforwardSectionsIso (X := Over.mk p) (Y := Over.mk T.structureMap)
      φ.hom T.projection T.cartesian.w
    let K := (groundCech p U F).obj
    let L := (H.mapCochainComplexPlus.obj J.complex).obj
    (ModuleCat.extendRestrictScalarsAdj φ.hom).homEquiv _ _
        (comparison φ.hom K n ≫ homologyMap c n) ≫
      R.map (homologyOnModels (s.hom ≫ (modelIdentification H J).hom) n) ≫
      ((L.sc n).mapHomologyIso R).inv ≫
      homologyMap (e.inv.mapCochainComplexPlus.app J.complex).hom n ≫
      homologyMap (E.mapCochainComplexPlus.map W.resolution).hom n =
    homologyOnModels (r.hom ≫ (modelIdentification E I).hom) n ≫
      homologyMap (E.mapCochainComplexPlus.map W.lift).hom n

end Specs.SchemeFoundations.PointwiseCechScalarUnitRoof

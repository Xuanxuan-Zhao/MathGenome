import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.AffineCoverCohomology
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.HigherImageBaseChangeMap

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex
open LinearAlgebraicGroups.Specs.OrderedCechComparison
open Specs.AdvancedHomologicalAlgebra.RightDerivedComposition (comparisonValue)
open Specs.SchemeFoundations.AffineCoverCohomology

universe u

namespace Specs.SchemeFoundations.ProperCechDerivedUnit

attribute [local instance] HasDerivedCategory.standard

set_option backward.isDefEq.respectTransparency false

variable {A B : CommRingCat.{u}} {X Y : Scheme.{u}}

abbrev restriction (φ : A ⟶ B) := ModuleCat.restrictScalars.{u} φ.hom

abbrev pullCover {J : Type u} (g : Y ⟶ X) (U : J → X.Opens) :=
  fun j => g ⁻¹ᵁ U j

/-- Derived global sections in coordinates over the structural ring. -/
abbrev groundDerivedSections (p : X ⟶ Spec A) (F : X.Modules) :=
  ((sectionsFunctor (Over.mk p)).rightDerivedFunctorPlus).obj
    ((DerivedCategory.Plus.singleFunctor X.Modules 0).obj F)

abbrev groundCech (p : X ⟶ Spec A) {J : Type u} [LinearOrder J] (U : J → X.Opens)
    (F : X.Modules) : CochainComplex.Plus (ModuleCat.{u} A) :=
  ⟨cechModel p U F, ⟨0, inferInstance⟩⟩

abbrev CechModelIso (p : X ⟶ Spec A) {J : Type u} [LinearOrder J] (U : J → X.Opens)
    (F : X.Modules) :=
  DerivedCategory.Plus.Q.obj (groundCech p U F) ≅ groundDerivedSections p F

/-- The map of extended Čech complexes induced by ordinary pullback of sections. -/
def cechRestrictionPlus (φ : A ⟶ B) (p : X ⟶ Spec A) (q : Y ⟶ Spec B)
    (g : Y ⟶ X) (w : g ≫ p = q ≫ Spec.map φ)
    {J : Type u} [LinearOrder J] (U : J → X.Opens)
    {F : X.Modules} {G : Y.Modules} (α : F ⟶ (Scheme.Modules.pushforward g).obj G) :
    groundCech p U F ⟶
      (restriction φ).mapCochainComplexPlus.obj (groundCech q (pullCover g U) G) := by
  let L := (orderedCechValue q (pullCover g U)).obj G
  let e := AdvancedHomologicalAlgebra.CechToCohomology.mapExtendIso
    (restriction φ) L intEmbedding
  exact (CochainComplex.plus _).homMk
    (extendMap (cechPullback (X := Over.mk p) (Y := Over.mk q) φ.hom g w U α)
      intEmbedding ≫ e.inv)

/-- The Čech models identify the canonical derived unit with pullback on
cochains. Both sides are compared in the derived sections of the derived
pushforward. The unit normalizations are those of the right derived functors. -/
def CechModelsComputeUnit (φ : A ⟶ B) (p : X ⟶ Spec A) (q : Y ⟶ Spec B)
    (g : Y ⟶ X) (w : g ≫ p = q ≫ Spec.map φ)
    {J : Type u} [LinearOrder J] (U : J → X.Opens) (F : X.Modules)
    (r : CechModelIso p U F)
    (s : CechModelIso q (pullCover g U) ((Scheme.Modules.pullback g).obj F)) : Prop :=
  let P := Scheme.Modules.pushforward g
  let E := sectionsFunctor (Over.mk p)
  let H := sectionsFunctor (Over.mk q)
  let R := restriction φ
  letI : E.Additive := inferInstanceAs ((sectionsFunctor (Over.mk p)).Additive)
  letI : H.Additive := inferInstanceAs ((sectionsFunctor (Over.mk q)).Additive)
  let G := (Scheme.Modules.pullback g).obj F
  let M := (DerivedCategory.Plus.singleFunctor Y.Modules 0).obj G
  let C := groundCech q (pullCover g U) G
  let d := DerivedCategory.Plus.Q.map
    (cechRestrictionPlus φ p q g w U (F := F) (G := G)
      ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app F))
  let e := pushforwardSectionsIso (X := Over.mk p) (Y := Over.mk q)
    φ.hom g w
  ∃ _h : IsIso ((comparisonValue H R).app M),
    d ≫ R.rightDerivedFunctorPlusUnit.app C ≫ R.rightDerivedFunctorPlus.map s.hom ≫
        inv ((comparisonValue H R).app M) ≫ e.inv.rightDerivedFunctorPlus.app M ≫
          (comparisonValue P E).app M =
      r.hom ≫ E.rightDerivedFunctorPlus.map (HigherImageBaseChangeMap.pullbackUnit g F)

/-- One source comparison works for every compatible pullback with affine intersections. -/
def comparisonType : Prop :=
  ∀ {A : CommRingCat.{u}} {X : Scheme.{u}} (p : X ⟶ Spec A)
    {J : Type u} [LinearOrder J] [Fintype J] (U : J → X.Opens),
    (⨆ j, U j) = ⊤ → AffineIntersections U →
    ∀ (F : X.Modules), F.IsQuasicoherent →
    ∃ r : CechModelIso p U F,
      ∀ {B : CommRingCat.{u}} (φ : A ⟶ B) {Y : Scheme.{u}} (q : Y ⟶ Spec B)
        (g : Y ⟶ X) (w : g ≫ p = q ≫ Spec.map φ),
        AffineIntersections (pullCover g U) →
        ((Scheme.Modules.pullback g).obj F).IsQuasicoherent →
        ∃ s : CechModelIso q (pullCover g U) ((Scheme.Modules.pullback g).obj F),
          CechModelsComputeUnit φ p q g w U F r s

end Specs.SchemeFoundations.ProperCechDerivedUnit

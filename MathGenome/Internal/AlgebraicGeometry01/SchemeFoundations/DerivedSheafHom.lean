import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.DerivedSheafHom
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedSchemeSections
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedSheafHomCochains
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedSheafHomLocalization
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedSheafHomComparison
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedSheafHomResolutions
import Batteries.Tactic.OpenPrivate

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite
open AdvancedHomologicalAlgebra.DerivedSectionsComposition (exactDerivedIdentification)
open AdvancedHomologicalAlgebra.RightDerivedComposition (comparisonIsoIff)
open AdvancedHomologicalAlgebra.ExactFunctorLocalization (plusFunctor)
open Specs.AdvancedHomologicalAlgebra.RightDerivedComposition (comparisonValue)
open Specs.AdvancedHomologicalAlgebra.AcyclicTermComparison (plusStalkValue)
open AdvancedHomologicalAlgebra.TotalRightDerivedFunctor (modelComparison)

set_option linter.style.haveILetI false
open Specs.SchemeFoundations
open Specs.SchemeFoundations.DerivedSheafHom

universe u

namespace SchemeFoundations.DerivedSheafHom

attribute [local instance] HasDerivedCategory.standard

open SchemeFoundations.DerivedSchemeSections
  (derivedSections openSections openSectionsIso openRestrictionInjective)

theorem restrictionPreservesInjectives : restrictionPreservesInjectivesType.{u} :=
  Cochains.restrictionPreservesInjectives

theorem extensionByZeroExact : extensionByZeroExactType.{u} :=
  Cochains.extensionByZeroExact

theorem flasqueHom : flasqueHomType.{u} :=
  Cochains.flasqueHom

/-- Both resolution comparisons hold for every presentation of the signed Hom model. -/
theorem resolutionComparisons : resolutionComparisonsType.{u} := by
  intro H S X
  constructor
  · intro A B I f hf
    exact Localization.sourceComparison
      (⟨S.sectionIso, S.section_naturality⟩ :
        DerivedSheafHomLocalizedModels.SectionModel (S.total X)) f I hf
  · intro B N I f _ hB hf
    let H' : DerivedSheafHomResolutions.InternalMaps.{u} :=
      ⟨H.map, H.app⟩
    let S' : DerivedSheafHomResolutions.SignedModel H' :=
      ⟨S.total, S.degreeIso, S.differential, S.map_degree⟩
    exact Resolutions.locallyFreePostcomposition H' S' X B.obj N I.obj f
      B.property.1 B.property.2 hB hf

private def parentInternalMaps (H : DerivedSheafHomCochains.InternalMaps.{u}) :
    InternalMaps.{u} where
  map := H.map
  app := H.app

theorem internalMaps : internalMapsType.{u} :=
  ⟨parentInternalMaps Cochains.internalHomMaps⟩

private def parentSignedModel {H : DerivedSheafHomCochains.InternalMaps.{u}}
    (S : DerivedSheafHomCochains.SignedModel H) :
    SignedModel (parentInternalMaps H) where
  total := S.total
  degreeIso := S.degreeIso
  differential := S.differential
  map_degree := S.map_degree
  boundedBelow := S.boundedBelow
  homotopy := S.homotopy
  restrictIso := S.restrictIso
  sectionIso := S.sectionIso
  section_naturality := S.section_naturality
  section_component := S.section_component

private def parentDerivedModel {H : DerivedSheafHomCochains.InternalMaps.{u}}
    {S : DerivedSheafHomCochains.SignedModel H}
    (D : DerivedSheafHomLocalizedModels.LocalizedModel S)
    {sh : DerivedSheafHomCochains.ShiftComparisons S}
    {ev : DerivedSheafHomCochains.UnitComparison S}
    (O : DerivedSheafHomLocalizedModels.OpenComparison D)
    (T : DerivedSheafHomLocalization.TriangulatedComparisons D sh)
    (E : DerivedSheafHomLocalizedModels.UnitComparison D ev) :
    DerivedModel (parentInternalMaps H) (parentSignedModel S) where
  rHom := D.rHom
  model := D.model
  openIso := O.iso
  firstShift := T.firstShift
  firstTriangles := T.firstTriangles
  secondShift := T.secondShift
  secondTriangles := T.secondTriangles
  unitIso := E.iso

private def parentSectionsComparison {H : DerivedSheafHomCochains.InternalMaps.{u}}
    {S : DerivedSheafHomCochains.SignedModel H}
    {D : DerivedSheafHomLocalizedModels.LocalizedModel S} {sh : DerivedSheafHomCochains.ShiftComparisons S}
    {ev : DerivedSheafHomCochains.UnitComparison S}
    (O : DerivedSheafHomLocalizedModels.OpenComparison D)
    {T : DerivedSheafHomLocalization.TriangulatedComparisons D sh}
    (E : DerivedSheafHomLocalizedModels.UnitComparison D ev)
    (C : DerivedSheafHomComparison.SectionsComparison D sh T) :
    SectionsComparison (parentDerivedModel D O T E) where
  linear := C.linear
  scalarOnMaps := C.scalarOnMaps
  comparison := C.comparison
  naturality := C.naturality
  computesOnModel := C.computesOnModel
  onCocycle := C.onCocycle
  baseIso := C.baseIso
  shiftSecond := C.shiftSecond
  shiftFirst := C.shiftFirst

/-- The section comparison uses the same localized functor and the same
triangulated shift structures as the signed representative comparison. -/
theorem construction : constructionType.{u} := by
  obtain ⟨⟨H, S, sh, cone, ev⟩⟩ := Cochains.construction.{u}
  obtain ⟨⟨D, O, T, _, E⟩⟩ := Localization.construction S sh cone ev
  obtain ⟨⟨T', C⟩⟩ := Comparison.construction (H := H) D sh ⟨T⟩
  exact ⟨⟨parentInternalMaps H, parentSignedModel S, parentDerivedModel D O T' E,
    parentSectionsComparison O E C⟩⟩

open private derivedIso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedSchemeSections in
/-- Computing derived sections on an ambient open agrees with restricting
the object in the derived category and taking sections on the open scheme. -/
def openDerivedSectionsIso {X : Scheme.{u}} (U : X.Opens) :
    derivedSections U ≅ restrictPlus U ⋙ (openSections U).rightDerivedFunctorPlus := by
  let J := onOpen U
  let G := openSections U
  haveI : PreservesFiniteLimits G := by
    dsimp [G, openSections]
    infer_instance
  have h : ∀ I : X.Modules, Injective I →
      IsIso (G.rightDerivedFunctorPlusUnith.app (plusStalkValue (J.obj I))) := by
    intro I hI
    haveI := openRestrictionInjective U I hI
    exact modelComparison _ _ G _ (fun n => by
      change Injective (((CochainComplex.singleFunctor U.toScheme.Modules 0).obj (J.obj I)).X n)
      infer_instance)
  letI := (comparisonIsoIff _ _ _ J G).mpr h
  letI : IsIso (comparisonValue J G) := NatIso.isIso_of_isIso_app _
  let eJ : plusFunctor J ≅ restrictPlus U :=
    ((DerivedCategory.TStructure.t.plus).fullyFaithfulι.whiskeringRight _).preimageIso
      (Iso.refl (plusFunctor J ⋙ DerivedCategory.Plus.ι))
  exact derivedIso (openSectionsIso U).symm ≪≫ asIso (comparisonValue J G) ≪≫
    isoWhiskerRight (exactDerivedIdentification J ≪≫ eJ) G.rightDerivedFunctorPlus

/-- Hypercohomology computed on the actual open subscheme recovers the
shifted derived morphisms, with the action of the open's section ring. -/
def openHypercohomologyComparison {H : InternalMaps.{u}} {S : SignedModel H}
    {D : DerivedModel H S} (C : SectionsComparison D) {X : Scheme.{u}}
    (U : X.Opens) (G : DerivedCategory.Bounded X.Modules)
    (M : DerivedCategory.Plus X.Modules) (r : ℤ) :
    letI := C.linear U.toScheme
    letI := Module.compHom (derivedMorphisms U G M r) U.topIso.inv.hom
    (((openSections U).rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} Γ(X, U)) r).obj
      ((restrictPlus U).obj ((D.rHom X).obj (op G, M)))) ≃ₗ[Γ(X, U)]
      derivedMorphisms U G M r := by
  let P := (D.rHom X).obj (op G, M)
  let e := (DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} Γ(X, U)) r).mapIso
    ((openDerivedSectionsIso U).app P)
  exact e.symm.toLinearEquiv.trans (C.comparison U G M r)

open SchemeFoundations.LineBundleSpecs (unit)

/-- Cohomology on the actual open subscheme is the group of shifted maps
out of its structure module in degree zero. -/
def openCohomologyAsMorphisms {H : InternalMaps.{u}} {S : SignedModel H}
    {D : DerivedModel H S} (C : SectionsComparison D) {X : Scheme.{u}}
    (U : X.Opens) (M : DerivedCategory.Plus X.Modules) (r : ℤ) :
    letI := C.linear U.toScheme
    let N := (onOpenDerived U).obj (DerivedCategory.Plus.ι.obj M)
    let L := (DerivedCategory.singleFunctor U.toScheme.Modules 0).obj (unit U.toScheme)
    letI := Module.compHom (L ⟶ N⟦r⟧) U.topIso.inv.hom
    (((openSections U).rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} Γ(X, U)) r).obj
      ((restrictPlus U).obj M)) ≃ₗ[Γ(X, U)] (L ⟶ N⟦r⟧) := by
  letI := C.linear U.toScheme
  let N := (onOpenDerived U).obj (DerivedCategory.Plus.ι.obj M)
  let L := (DerivedCategory.singleFunctor U.toScheme.Modules 0).obj (unit U.toScheme)
  let G := ((singleBounded X 0 ⋙ boundedQ X).obj (unit X))
  letI := Module.compHom (L ⟶ N⟦r⟧) U.topIso.inv.hom
  letI := Module.compHom (derivedMorphisms U G M r) U.topIso.inv.hom
  let e := ((restrictPlus U ⋙ (openSections U).rightDerivedFunctorPlus) ⋙
    DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} Γ(X, U)) r).mapIso
      ((D.unitIso X).app M)
  let eA : (onOpenDerived U).obj (DerivedCategory.Bounded.ι.obj G) ≅ L :=
    ((onOpen U).mapDerivedCategorySingleFunctor 0).app (unit X) ≪≫
    (DerivedCategory.singleFunctor U.toScheme.Modules 0).mapIso
      (Scheme.Modules.restrictUnitIso U.ι)
  let u := Linear.homCongr Γ(U.toScheme, ⊤) eA (Iso.refl (N⟦r⟧))
  let u' : derivedMorphisms U G M r ≃ₗ[Γ(X, U)] (L ⟶ N⟦r⟧) :=
    { __ := u.toAddEquiv
      map_smul' := fun a x => u.map_smul (U.topIso.inv.hom a) x }
  exact e.symm.toLinearEquiv.trans ((openHypercohomologyComparison C U G M r).trans u')

end SchemeFoundations.DerivedSheafHom

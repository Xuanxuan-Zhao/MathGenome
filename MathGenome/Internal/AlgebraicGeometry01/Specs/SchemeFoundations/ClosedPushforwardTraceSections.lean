import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.DerivedSchemeSections
import MathGenome.Internal.AdvancedHomologicalAlgebra.Specs.AdvancedHomologicalAlgebra.GrothendieckEdges
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.CategoryTheory.Shift.ShiftedHom

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry

namespace Specs.SchemeFoundations.ClosedPushforwardTraceSections

open _root_.SchemeFoundations.DerivedSchemeSections (sections baseScalars inverseImageScalars)
open Specs.SchemeFoundations.DerivedSchemeSections (derivedBaseSectionsValue)
open AdvancedHomologicalAlgebra.GrothendieckEdges (degreeZeroUnit)

universe u

attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

variable {X Y : Scheme.{u}} {A : CommRingCat.{u}}

abbrev globalSections (p : X ⟶ Spec A) := sections (⊤ : X.Opens) ⋙ baseScalars p ⊤

abbrev derivedGlobalSections (p : X ⟶ Spec A) := derivedBaseSectionsValue p ⊤

instance (p : X ⟶ Spec A) : (derivedGlobalSections p).CommShift ℤ :=
  inferInstanceAs ((globalSections p).rightDerivedFunctorPlus.CommShift ℤ)

/-- The base-linear section identification uses composition of the actual
ring maps and acts by the identity on sections. -/
def sectionsCompIso (i : X ⟶ Y) (p : Y ⟶ Spec A) :
    Scheme.Modules.pushforward i ⋙ globalSections p ≅ globalSections (i ≫ p) := by
  let T := inverseImageScalars i (⊤ : Y.Opens)
  let e : Scheme.Modules.pushforward i ⋙ sections ⊤ ≅ sections ⊤ ⋙ T := Iso.refl _
  refine (associator _ _ _).symm ≪≫ isoWhiskerRight e _ ≪≫
    associator _ _ _ ≪≫ isoWhiskerLeft _ (ModuleCat.restrictScalarsComp' _ _ _ ?_).symm
  change ((Scheme.ΓSpecIso _).inv ≫ (i ≫ p).appLE ⊤ ⊤ le_top).hom =
    (((Scheme.ΓSpecIso _).inv ≫ p.appLE ⊤ ⊤ le_top) ≫ i.app ⊤).hom
  apply congrArg CommRingCat.Hom.hom
  simp only [Scheme.Hom.appLE, Scheme.Hom.preimage_top, Scheme.Hom.comp_app, homOfLE_refl,
    CategoryTheory.op_id, Category.assoc]
  change (Scheme.ΓSpecIso _).inv ≫ p.appTop ≫ i.appTop ≫
      X.presheaf.map (𝟙 (op (⊤ : X.Opens))) =
    (Scheme.ΓSpecIso _).inv ≫ p.appTop ≫ Y.presheaf.map (𝟙 (op (⊤ : Y.Opens))) ≫ i.appTop
  rw [X.presheaf.map_id, Y.presheaf.map_id, Category.id_comp, Category.comp_id]

section Exact
variable (i : X ⟶ Y) [PreservesFiniteColimits (Scheme.Modules.pushforward i)]

/-- The bounded-below restriction of the actual exact functor on derived
categories. Its termwise model is fixed by `pushModelIso`. -/
def exactPush :
    DerivedCategory.Plus X.Modules ⥤ DerivedCategory.Plus Y.Modules :=
  ObjectProperty.lift _ (DerivedCategory.Plus.ι ⋙ (Scheme.Modules.pushforward i).mapDerivedCategory)
    (by
      rintro ⟨L, hL⟩
      obtain ⟨n, K, e, hK⟩ := hL
      letI := hK
      exact ⟨n, _, (Scheme.Modules.pushforward i).mapDerivedCategory.mapIso e ≪≫
        (Scheme.Modules.pushforward i).mapDerivedCategoryFactors.app K, inferInstance⟩)

instance : (exactPush i).CommShift ℤ := ObjectProperty.commShiftLift ..

def pushModelIso (I : CochainComplex.Plus X.Modules) :
    (exactPush i).obj (DerivedCategory.Plus.Q.obj I) ≅
      DerivedCategory.Plus.Q.obj ((Scheme.Modules.pushforward i).mapCochainComplexPlus.obj I) :=
  DerivedCategory.Plus.ι.preimageIso ((Scheme.Modules.pushforward i).mapDerivedCategoryFactors.app I.obj)

end Exact

def exactPushStalkType :=
  ∀ {X Y : Scheme.{u}} (i : X ⟶ Y) [PreservesFiniteColimits (Scheme.Modules.pushforward i)],
    DerivedCategory.Plus.singleFunctor X.Modules 0 ⋙ exactPush i ≅
      Scheme.Modules.pushforward i ⋙ DerivedCategory.Plus.singleFunctor Y.Modules 0

/-- The exact image of the single complex, with the canonical termwise
single-complex comparison. -/
def exactPushStalkValue : exactPushStalkType.{u} := fun {X Y} i _ =>
  ((FullyFaithful.ofFullyFaithful (DerivedCategory.Plus.ι (C := Y.Modules))).whiskeringRight
      X.Modules).preimageIso
    ((Scheme.Modules.pushforward i).mapDerivedCategorySingleFunctor 0)

section Exact
variable (i : X ⟶ Y) [PreservesFiniteColimits (Scheme.Modules.pushforward i)]

abbrev sectionsPushIsoType (p : Y ⟶ Spec A) :=
  exactPush i ⋙ derivedGlobalSections p ≅ derivedGlobalSections (i ≫ p)

/-- The comparison on complexes is induced by the termwise sections
identification and the two canonical derived comparison maps. -/
def OnComplexAt (p : Y ⟶ Spec A) (e : sectionsPushIsoType i p)
    (I : CochainComplex.Plus X.Modules) : Prop :=
  (globalSections (i ≫ p)).rightDerivedFunctorPlusUnit.app I ≫
      e.inv.app (DerivedCategory.Plus.Q.obj I) =
    DerivedCategory.Plus.Q.map ((sectionsCompIso i p).inv.mapCochainComplexPlus.app I) ≫
      (globalSections p).rightDerivedFunctorPlusUnit.app
        ((Scheme.Modules.pushforward i).mapCochainComplexPlus.obj I) ≫
      (derivedGlobalSections p).map (pushModelIso i I).inv

def OnComplex (p : Y ⟶ Spec A) (e : sectionsPushIsoType i p) : Prop :=
  ∀ I, OnComplexAt i p e I

/-- The comparison for an ordinary pushed sheaf in degree zero. -/
def sectionsStalkIso (p : Y ⟶ Spec A) (e : sectionsPushIsoType i p) (E : X.Modules) :
    (derivedGlobalSections p).obj
        ((DerivedCategory.Plus.singleFunctor Y.Modules 0).obj ((Scheme.Modules.pushforward i).obj E)) ≅
      (derivedGlobalSections (i ≫ p)).obj ((DerivedCategory.Plus.singleFunctor X.Modules 0).obj E) :=
  (derivedGlobalSections p).mapIso ((exactPushStalkValue i).symm.app E) ≪≫ e.app _

def ShiftedMapFormula (p : Y ⟶ Spec A) (e : sectionsPushIsoType i p) : Prop :=
  ∀ (E : X.Modules) (L : DerivedCategory.Plus X.Modules) (a : ℤ)
    (f : ShiftedHom ((DerivedCategory.Plus.singleFunctor X.Modules 0).obj E) L a),
    (derivedGlobalSections p).map ((exactPushStalkValue i).inv.app E) ≫
        (f.map (exactPush i)).map (derivedGlobalSections p) ≫ (e.hom.app L)⟦a⟧' =
      (sectionsStalkIso i p e E).hom ≫ f.map (derivedGlobalSections (i ≫ p))

end Exact

/-- The cohomology class of a global section uses the map from the single
complex of underived sections to derived sections, then degree-zero homology. -/
abbrev globalSectionClass (p : X ⟶ Spec A) (E : X.Modules) :=
  (degreeZeroUnit (globalSections p)).app E

abbrev structureModule (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

def unitSection (p : X ⟶ Spec A) : (globalSections p).obj (structureModule X) :=
  (1 : Γ(X, ⊤))

def pushedUnitSection (i : X ⟶ Y) (p : Y ⟶ Spec A) :
    (globalSections p).obj ((Scheme.Modules.pushforward i).obj (structureModule X)) :=
  (1 : Γ(X, ⊤))

/-- All comparisons, including the normalization of the trace input, hold for
a closed immersion into a locally Noetherian scheme over an affine base. -/
def closedSectionsType : Prop :=
  ∀ {X Y : Scheme.{u}} {A : CommRingCat.{u}} (i : X ⟶ Y) (p : Y ⟶ Spec A)
    [IsClosedImmersion i] [IsLocallyNoetherian Y],
    ∃ h : PreservesFiniteColimits (Scheme.Modules.pushforward i),
      letI := h
      ∃ e : sectionsPushIsoType i p,
        OnComplex i p e ∧
        (∀ e' : sectionsPushIsoType i p,
          (∀ I : CochainComplex.Plus X.Modules, (∀ n : ℤ, Injective (I.obj.X n)) →
            OnComplexAt i p e' I) → e' = e) ∧
        e.hom.CommShift ℤ ∧ ShiftedMapFormula i p e ∧
        (∀ E : X.Modules,
          globalSectionClass p ((Scheme.Modules.pushforward i).obj E) ≫
            (DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} A) 0).map
              (sectionsStalkIso i p e E).hom =
          (sectionsCompIso i p).hom.app E ≫ globalSectionClass (i ≫ p) E) ∧
        ((DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} A) 0).map
              (sectionsStalkIso i p e (structureModule X)).hom
              (globalSectionClass p _ (pushedUnitSection i p)) =
          globalSectionClass (i ≫ p) _ (unitSection (i ≫ p))) ∧
        (IsEmpty X → ∀ L : DerivedCategory.Plus X.Modules,
          IsZero ((exactPush i ⋙ derivedGlobalSections p).obj L) ∧
          IsZero ((derivedGlobalSections (i ≫ p)).obj L))

end Specs.SchemeFoundations.ClosedPushforwardTraceSections

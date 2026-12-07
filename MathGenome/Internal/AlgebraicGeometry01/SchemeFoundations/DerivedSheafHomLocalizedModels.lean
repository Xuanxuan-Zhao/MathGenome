import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.DerivedSheafHomLocalizedModels
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedSchemeSections
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
import Batteries.Tactic.OpenPrivate
import Mathlib.CategoryTheory.Localization.Opposite
import Mathlib.CategoryTheory.Localization.Prod

noncomputable section

set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Pretriangulated CategoryTheory.Pretriangulated.Opposite
open CategoryTheory.Preadditive CategoryTheory.Functor CochainComplex.HomComplex
open Specs.SchemeFoundations.DerivedSheafHomCochains
open Specs.SchemeFoundations.DerivedSheafHomLocalizedModels

universe u

namespace SchemeFoundations.DerivedSheafHom.LocalizedModels

attribute [local instance] HasDerivedCategory.standard

variable {X : Scheme.{u}}

/-- The restricted bounded-below injective model is K-injective on the
actual open scheme. -/
theorem restrictedIsKInjective (U : X.Opens) (I : InjectiveComplex X) :
    ((onOpenComplex U).obj I.obj).IsKInjective := by
  obtain ⟨l, hl⟩ := I.property.1
  let J := (onOpenComplex U).obj I.obj
  have inj (n : ℤ) : Injective (J.X n) :=
    DerivedSchemeSections.openRestrictionInjective U (I.obj.X n) (I.property.2 n)
  have hJ : J.IsStrictlyGE l := by dsimp [J]; infer_instance
  exact CochainComplex.isKInjective_of_injective J l

/-- The additive shifted-morphism comparison on a K-injective target. -/
def shiftedHomEquiv {Y : Scheme.{u}} (A I : Complex Y) [I.IsKInjective] (r : ℤ) :
    (CochainComplex.HomComplex A I).homology r ≃+
      (DerivedCategory.Q.obj A ⟶ (DerivedCategory.Q.obj I)⟦r⟧) :=
  let Q := DerivedCategory.Qh (C := Y.Modules)
  let K := (HomotopyCategory.quotient Y.Modules (.up ℤ)).obj A
  let L := (HomotopyCategory.quotient Y.Modules (.up ℤ)).obj (I⟦r⟧)
  let eA := (DerivedCategory.quotientCompQhIso Y.Modules).app A
  let eI := (DerivedCategory.quotientCompQhIso Y.Modules).app (I⟦r⟧) ≪≫
    (DerivedCategory.Q.commShiftIso r).app I
  (homologyAddEquiv A I r).trans <|
    (CohomologyClass.homAddEquiv (K := A) (L := I) (n := r)).trans <|
      (AddEquiv.ofBijective
        (show (K ⟶ L) →+ (Q.obj K ⟶ Q.obj L) from Q.mapAddHom)
        (CochainComplex.IsKInjective.Qh_map_bijective K (I⟦r⟧))).trans <|
      (Linear.homCongr ℤ eA.symm eI).toAddEquiv

lemma shiftedHomEquiv_onCocycle {Y : Scheme.{u}} (A I : Complex Y) [I.IsKInjective]
    (r : ℤ) (z : Cocycle A I r) :
    shiftedHomEquiv A I r ((homologyAddEquiv A I r).symm (CohomologyClass.mk z)) =
      DerivedCategory.Q.map (Cocycle.equivHomShift.symm z) ≫
        (DerivedCategory.Q.commShiftIso r).hom.app I := by
  let e := DerivedCategory.quotientCompQhIso Y.Modules
  change (e.inv.app A ≫ DerivedCategory.Qh.map (CohomologyClass.toHom
      (homologyAddEquiv A I r ((homologyAddEquiv A I r).symm (CohomologyClass.mk z))))) ≫
       (e.hom.app (I⟦r⟧) ≫ (DerivedCategory.Q.commShiftIso r).hom.app I) = _
  rw [AddEquiv.apply_symm_apply, CohomologyClass.toHom_mk]
  let f := Cocycle.equivHomShift.symm z
  have h := e.inv.naturality f
  change DerivedCategory.Q.map f ≫ e.inv.app (I⟦r⟧) =
    e.inv.app A ≫ DerivedCategory.Qh.map ((HomotopyCategory.quotient _ _).map f) at h
  rw [← h, Category.assoc]
  simp [f]

lemma ordinaryMap_onCocycle {A A' B B' : Complex X} (f : A' ⟶ A) (g : B ⟶ B')
    (r : ℤ) (z : Cocycle A B r) :
    homologyAddEquiv A' B' r
        (HomologicalComplex.homologyMap (ordinaryMap f g) r
          ((homologyAddEquiv A B r).symm (CohomologyClass.mk z))) =
      CohomologyClass.mk ((z.precomp f).postcomp g) := by
  let K := CochainComplex.HomComplex A B
  let L := CochainComplex.HomComplex A' B'
  let φ : K.sc r ⟶ L.sc r := (HomologicalComplex.shortComplexFunctor _ (.up ℤ) r).map
    (ordinaryMap f g)
  let hK := CochainComplex.HomComplex.leftHomologyData A B r
  let hL := CochainComplex.HomComplex.leftHomologyData A' B' r
  let h := ShortComplex.leftHomologyMapData φ hK hL
  have hc : h.φK z = (z.precomp f).postcomp g := by
    apply Cocycle.ext
    exact congr($(h.commi) z)
  have hc' : h.φH (CohomologyClass.mk z) = CohomologyClass.mk ((z.precomp f).postcomp g) :=
    (congr($(h.commπ) z) : h.φH (CohomologyClass.mk z) = CohomologyClass.mk (h.φK z)).trans
      (congrArg CohomologyClass.mk hc)
  change (hK.homologyIso.inv ≫ ShortComplex.homologyMap φ ≫ hL.homologyIso.hom)
    (CohomologyClass.mk z) = _
  rw [h.homologyMap_comm, Iso.inv_hom_id_assoc]
  exact hc'

open AdvancedHomologicalAlgebra.ExactFunctorLocalization (complexCohomologyIso)

/-- A sectionwise quasi-isomorphism sheafifies to a quasi-isomorphism. -/
theorem quasiIsoOfSections {A B : Complex X} (f : A ⟶ B)
    (h : ∀ U : X.Opens, QuasiIso ((underlyingSections U).map f)) : QuasiIso f := by
  let J := Opens.grothendieckTopology X.toTopCat
  let D := AddCommGrpCat.{u}
  let F := Scheme.Modules.toPresheaf X
  let G := presheafToSheaf J D
  let T := SheafOfModules.toSheaf X.ringCatSheaf
  let E := sheafToPresheaf J D
  letI : F.Additive := ⟨by intros; rfl⟩
  letI : G.Additive := by dsimp [G, J, D]; infer_instance
  letI : T.Additive := inferInstanceAs (SheafOfModules.toSheaf.{u} X.ringCatSheaf).Additive
  letI : G.PreservesHomology := by dsimp [G, J, D]; infer_instance
  letI : T.PreservesHomology := inferInstanceAs
    (SheafOfModules.toSheaf.{u} X.ringCatSheaf).PreservesHomology
  letI : T.ReflectsIsomorphisms := inferInstanceAs
    (SheafOfModules.toSheaf.{u} X.ringCatSheaf).ReflectsIsomorphisms
  let F' := F.mapHomologicalComplex (.up ℤ)
  have hf : QuasiIso (F'.map f) := by
    constructor
    intro r
    apply (quasiIsoAt_iff_isIso_homologyMap _ _).mpr
    apply (NatTrans.isIso_iff_isIso_app _).mpr
    intro U
    let ev := (evaluation (X.Opens)ᵒᵖ D).obj U
    let H := HomologicalComplex.homologyFunctor (TopCat.Presheaf D X) (.up ℤ) r
    let φ := F'.map f
    have hp := h U.unop
    have he : QuasiIso ((ev.mapHomologicalComplex (.up ℤ)).map φ) := hp
    have hh : IsIso (HomologicalComplex.homologyMap
        ((ev.mapHomologicalComplex (.up ℤ)).map φ) r) := inferInstance
    exact (NatIso.isIso_map_iff (complexCohomologyIso ev r) φ).mp hh
  have e : F ⋙ G ≅ T :=
    isoWhiskerRight (SheafOfModules.toSheafCompSheafToPresheafIso X.ringCatSheaf).symm G ≪≫
      Functor.associator T E G ≪≫ isoWhiskerLeft T (sheafificationNatIso J D).symm ≪≫
      Functor.rightUnitor T
  let e' := Functor.mapHomologicalComplexCompIso e (.up ℤ)
  have hg : QuasiIso ((G.mapHomologicalComplex (.up ℤ)).map (F'.map f)) := inferInstance
  have ht : QuasiIso ((T.mapHomologicalComplex (.up ℤ)).map f) :=
    (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoOfNatIso e' (Arrow.mk f))).mp hg
  exact (HomologicalComplex.quasiIso_map_iff_of_preservesHomology f T).mp ht

/-- The identification with localized morphisms intertwines precomposition and postcomposition. -/
theorem shiftedHomEquiv_naturality {A B I J : Complex X} [I.IsKInjective] [J.IsKInjective]
    (f : B ⟶ A) (g : I ⟶ J) (r : ℤ) (x : (CochainComplex.HomComplex A I).homology r) :
    shiftedHomEquiv B J r (HomologicalComplex.homologyMap (ordinaryMap f g) r x) =
      DerivedCategory.Q.map f ≫ shiftedHomEquiv A I r x ≫
        (shiftFunctor (DC X) r).map (DerivedCategory.Q.map g) := by
  obtain ⟨z, hz⟩ := CohomologyClass.mk_surjective (homologyAddEquiv A I r x)
  have hx : x = (homologyAddEquiv A I r).symm (CohomologyClass.mk z) :=
    (homologyAddEquiv A I r).injective (hz.symm.trans (AddEquiv.apply_symm_apply _ _).symm)
  subst x
  have hm : HomologicalComplex.homologyMap (ordinaryMap f g) r
      ((homologyAddEquiv A I r).symm (CohomologyClass.mk z)) =
    (homologyAddEquiv B J r).symm (CohomologyClass.mk ((z.precomp f).postcomp g)) :=
    (homologyAddEquiv B J r).injective ((ordinaryMap_onCocycle f g r z).trans
      (AddEquiv.apply_symm_apply _ _).symm)
  rw [hm, shiftedHomEquiv_onCocycle, shiftedHomEquiv_onCocycle]
  let Q : Complex X ⥤ DC X := DerivedCategory.Q
  have h : Q.map ((shiftFunctor (Complex X) r).map g) ≫ (Q.commShiftIso r).hom.app J =
      (Q.commShiftIso r).hom.app I ≫ (shiftFunctor (DC X) r).map (Q.map g) :=
    (Q.commShiftIso r).hom.naturality g
  simp only [Cocycle.equivHomShift_symm_postcomp, Cocycle.equivHomShift_symm_precomp,
    Functor.map_comp, Category.assoc]
  exact congrArg (fun a => Q.map f ≫ Q.map (Cocycle.equivHomShift.symm z) ≫ a) h

/-- On K-injective coefficients the two-variable ordinary Hom map preserves quasi-isomorphisms. -/
theorem ordinaryMapQuasiIso {A B I J : Complex X} [I.IsKInjective] [J.IsKInjective]
    (f : B ⟶ A) (g : I ⟶ J) [QuasiIso f] [QuasiIso g] : QuasiIso (ordinaryMap f g) := by
  constructor
  intro r
  apply (quasiIsoAt_iff_isIso_homologyMap _ _).mpr
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  let e := shiftedHomEquiv A I r
  let e' := shiftedHomEquiv B J r
  let c := Linear.homCongr ℤ (asIso (DerivedCategory.Q.map f)).symm
    ((shiftFunctor (DC X) r).mapIso (asIso (DerivedCategory.Q.map g)))
  refine (Function.Bijective.of_comp_iff' e'.bijective _).mp ?_
  change Function.Bijective (fun x => e' (HomologicalComplex.homologyMap (ordinaryMap f g) r x))
  have h (x : (CochainComplex.HomComplex A I).homology r) :
      e' (HomologicalComplex.homologyMap (ordinaryMap f g) r x) = c (e x) := by
    rw [shiftedHomEquiv_naturality]
    exact (Category.assoc _ _ _).symm
  rw [show (fun x => e' (HomologicalComplex.homologyMap (ordinaryMap f g) r x)) =
      (fun x => c (e x)) from funext h]
  exact c.bijective.comp e.bijective


theorem shiftedMorphisms : shiftedMorphismsType.{u} :=
  ⟨⟨shiftedHomEquiv, shiftedHomEquiv_onCocycle, shiftedHomEquiv_naturality⟩⟩

/-- The ordinary section comparison is sufficient for two-variable invariance. -/
theorem mapQuasiIsoOfSections {F : (Complex X)ᵒᵖ × Complex X ⥤ Complex X}
    (S : SectionModel F) {A B : Complex X} {I J : InjectiveComplex X}
    (f : B ⟶ A) (g : I.obj ⟶ J.obj) [QuasiIso f] [QuasiIso g] :
    QuasiIso (F.map (X := (op A, I.obj)) (Y := (op B, J.obj)) (f.op, g)) := by
  apply quasiIsoOfSections
  intro U
  letI := restrictedIsKInjective U I
  letI := restrictedIsKInjective U J
  haveI : QuasiIso ((onOpenComplex U).map f) := inferInstance
  haveI : QuasiIso ((onOpenComplex U).map g) := inferInstance
  exact (quasiIso_iff_of_arrow_mk_iso _ _
    (Arrow.isoMk (S.iso U A I.obj) (S.iso U B J.obj)
      (S.naturality U f g).symm)).mpr
        (ordinaryMapQuasiIso ((onOpenComplex U).map f) ((onOpenComplex U).map g))

theorem sourceComparison : sourceComparisonType.{u} := by
  intro X F S A B f I hf
  exact mapQuasiIsoOfSections (I := I) (J := I) S f (𝟙 I.obj)

open HomotopicalAlgebra
open scoped CochainComplex.Plus.modelCategoryQuillen

set_option synthInstance.maxHeartbeats 120000 in
private def injectiveFibrantEquiv (X : Scheme.{u}) :
    FibrantObject (CochainComplex.Plus X.Modules) ≌ InjectiveComplex X where
  functor :=
    { obj K := ⟨K.obj.obj, K.obj.property,
        (CochainComplex.Plus.modelCategoryQuillen.isFibrant_iff K.obj).mp K.property⟩
      map f := (injectivePlus X).homMk f.hom.hom }
  inverse :=
    { obj K := ⟨⟨K.obj, K.property.1⟩,
        (CochainComplex.Plus.modelCategoryQuillen.isFibrant_iff _).mpr K.property.2⟩
      map f := (fibrantObjects _).homMk ((CochainComplex.plus X.Modules).homMk f.hom) }
  unitIso := Iso.refl _
  counitIso := Iso.refl _

/-- The injective representative category localizes to the actual bounded-below derived category. -/
theorem injectiveQ_isLocalization (X : Scheme.{u}) :
    (injectiveQ X).IsLocalization (injectiveHomProperty X) := by
  let C := CochainComplex.Plus X.Modules
  let Q := DerivedCategory.Plus.Q (C := X.Modules)
  let F := FibrantObject.localizerMorphism C
  let Q' := F.functor ⋙ Q
  haveI : Q.IsLocalization (weakEquivalences C) :=
    inferInstanceAs (Q.IsLocalization (CochainComplex.Plus.quasiIso X.Modules))
  haveI : Q'.IsLocalization (weakEquivalences (FibrantObject C)) :=
    LocalizerMorphism.IsLocalizedEquivalence.isLocalization F Q
  refine Functor.IsLocalization.of_equivalence_source Q'
    (weakEquivalences (FibrantObject C)) (injectiveQ X) (injectiveHomProperty X)
    (injectiveFibrantEquiv X) ?_ ?_ (Iso.refl _)
  · intro A B f hf
    exact MorphismProperty.le_isoClosure _ _ hf
  · intro A B f hf
    exact Localization.inverts Q (CochainComplex.Plus.quasiIso X.Modules) _ hf

private instance {X : Scheme.{u}} :
    (injectiveQ X).IsLocalization (injectiveHomProperty X) := injectiveQ_isLocalization X

private abbrev sheafHomProperty (X : Scheme.{u}) :=
  ((HomologicalComplex.quasiIso X.Modules (.up ℤ)).op).prod (injectiveHomProperty X)

private lemma invertedByRepresentativeHom {H : InternalMaps.{u}} (S : SignedModel H)
    (X : Scheme.{u}) :
    (sheafHomProperty X).IsInvertedBy (representativeHom S X) := by
  intro A B f hf
  haveI : QuasiIso f.1.unop := hf.1
  haveI : QuasiIso f.2.hom := hf.2
  haveI := mapQuasiIsoOfSections (I := A.2) (J := B.2) (SectionModel.ofSigned S X)
    f.1.unop f.2.hom
  change IsIso (DerivedCategory.Q.map (totalMap S f.1.unop f.2.hom))
  infer_instance

/-- Sheaf-valued derived Hom with arbitrary source and bounded-below coefficients.
The output is allowed to be unbounded in this construction. -/
def derivedHomUnbounded {H : InternalMaps.{u}} (S : SignedModel H) (X : Scheme.{u}) :
    (DC X)ᵒᵖ × DerivedCategory.Plus X.Modules ⥤ DC X :=
  Localization.lift (representativeHom S X) (invertedByRepresentativeHom S X) (homLocalization X)

/-- The two-variable factorization is natural in the representative complexes. -/
def derivedHomUnboundedFactors {H : InternalMaps.{u}} (S : SignedModel H) (X : Scheme.{u}) :
    homLocalization X ⋙ derivedHomUnbounded S X ≅ representativeHom S X :=
  Localization.fac (representativeHom S X) (invertedByRepresentativeHom S X) (homLocalization X)

private theorem boundedQ_essSurj (X : Scheme.{u}) : (boundedQ X).EssSurj where
  mem_essImage K := by
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := K.property
    obtain ⟨L, hL, hL', ⟨e⟩⟩ :=
      DerivedCategory.exists_iso_Q_obj_of_isGE_of_isLE K.obj a b
    let L' : BoundedComplex X := ⟨L, ⟨a, hL⟩, ⟨b, hL'⟩⟩
    exact ⟨L', ⟨DerivedCategory.Bounded.ι.preimageIso e.symm⟩⟩

abbrev boundedHomToDerived {H : InternalMaps.{u}} (S : SignedModel H) (X : Scheme.{u}) :=
  (DerivedCategory.Bounded.ι.op.prod (𝟭 (DerivedCategory.Plus X.Modules))) ⋙
    derivedHomUnbounded S X

private theorem derivedHomBounded_boundedBelow {H : InternalMaps.{u}} (S : SignedModel H)
    (X : Scheme.{u})
    (K : (DerivedCategory.Bounded X.Modules)ᵒᵖ × DerivedCategory.Plus X.Modules) :
    DerivedCategory.TStructure.t.plus ((boundedHomToDerived S X).obj K) := by
  obtain ⟨A, ⟨eA⟩⟩ := (boundedQ_essSurj X).mem_essImage K.1.unop
  obtain ⟨I, ⟨eI⟩⟩ := (Localization.essSurj (injectiveQ X) (injectiveHomProperty X)).mem_essImage K.2
  let P : CochainComplex.Plus X.Modules := ⟨totalObj S A.obj I.obj,
    S.boundedBelow A ⟨I.obj, I.property.1⟩⟩
  let e := ((derivedHomUnboundedFactors S X).app (op A.obj, I)).symm ≪≫
    (boundedHomToDerived S X).mapIso ((Iso.op eA.symm).prod eI)
  obtain ⟨n, hn⟩ := P.property
  exact ⟨n, P.obj, e.symm, hn⟩

/-- The common derived sheaf Hom for bounded source and bounded-below coefficients. -/
def derivedHomBounded {H : InternalMaps.{u}} (S : SignedModel H) (X : Scheme.{u}) :
    (DerivedCategory.Bounded X.Modules)ᵒᵖ × DerivedCategory.Plus X.Modules ⥤
      DerivedCategory.Plus X.Modules :=
  DerivedCategory.TStructure.t.plus.lift (boundedHomToDerived S X)
    (derivedHomBounded_boundedBelow S X)

/-- The bounded bifunctor computes the signed Hom complex of every pair of representatives. -/
def derivedHomBoundedFactors {H : InternalMaps.{u}} (S : SignedModel H) (X : Scheme.{u}) :
    ((boundedQ X).op.prod (injectiveQ X)) ⋙ derivedHomBounded S X ≅
      modelPlus S X ⋙ DerivedCategory.Plus.Q := by
  apply ((Functor.FullyFaithful.ofFullyFaithful DerivedCategory.Plus.ι).whiskeringRight _).preimageIso
  refine NatIso.ofComponents (fun K => (derivedHomUnboundedFactors S X).app (op K.1.unop.obj, K.2) ≪≫
    ((DerivedCategory.Plus.QCompιIso _).app ((modelPlus S X).obj K)).symm) ?_
  intro K L f
  have ha := (derivedHomUnboundedFactors S X).hom.naturality
    (((bounded X).ι.op.prod (𝟭 _)).map f)
  have hb := (DerivedCategory.Plus.QCompιIso X.Modules).inv.naturality
    ((modelPlus S X).map f)
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun h => h ≫ _) ha).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (fun h => (derivedHomUnboundedFactors S X).hom.app
            (((bounded X).ι.op.prod (𝟭 (InjectiveComplex X))).obj K) ≫ h) hb).trans
          (Category.assoc _ _ _).symm)))


def localizedModel {H : InternalMaps.{u}} (S : SignedModel H) : LocalizedModel S where
  rHom := derivedHomBounded S
  model := derivedHomBoundedFactors S

theorem localization : localizationType.{u} :=
  fun S => ⟨localizedModel S⟩



theorem realize_hom {H : InternalMaps.{u}} (S : SignedModel H)
    (A : BoundedComplex X) (I : InjectiveComplex X) :
    ((localizedModel S).realize A I).hom =
      (derivedHomUnboundedFactors S X).hom.app (op A.obj, I) := by
  let F := ((boundedQ X).op.prod (injectiveQ X)) ⋙ derivedHomBounded S X
  let G := modelPlus S X ⋙ DerivedCategory.Plus.Q
  let e : F ⋙ DerivedCategory.Plus.ι ≅ G ⋙ DerivedCategory.Plus.ι :=
    isoWhiskerLeft ((bounded X).ι.op.prod (𝟭 (InjectiveComplex X)))
      (derivedHomUnboundedFactors S X) ≪≫
    isoWhiskerLeft (modelPlus S X) (DerivedCategory.Plus.QCompιIso X.Modules).symm
  have h := congrArg (fun t => t.app (op A, I))
    (((Functor.FullyFaithful.ofFullyFaithful DerivedCategory.Plus.ι).whiskeringRight _).map_preimage
      e.hom)
  change DerivedCategory.Plus.ι.map ((derivedHomBoundedFactors S X).hom.app (op A, I)) =
    (derivedHomUnboundedFactors S X).hom.app (op A.obj, I) ≫
      (DerivedCategory.Plus.QCompιIso X.Modules).inv.app ((modelPlus S X).obj (op A, I)) at h
  change DerivedCategory.Plus.ι.map ((derivedHomBoundedFactors S X).hom.app (op A, I)) ≫
      (DerivedCategory.Plus.QCompιIso X.Modules).hom.app ((modelPlus S X).obj (op A, I)) = _
  rw [h, Category.assoc, Iso.inv_hom_id_app]
  exact Category.comp_id _

section OpenRestriction

private abbrev restrictInj {X : Scheme.{u}} (U : X.Opens) :=
  restrictInjectiveComplex U (DerivedSchemeSections.openRestrictionInjective U)

abbrev injectiveToPlus (X : Scheme.{u}) :=
  (injectivePlus X).ιOfLE (fun _ h => h.1)

private def restrictInjectiveQIso {X : Scheme.{u}} (U : X.Opens) :
    injectiveQ X ⋙ restrictPlus U ≅ restrictInj U ⋙ injectiveQ U.toScheme :=
  ((Functor.FullyFaithful.ofFullyFaithful DerivedCategory.Plus.ι).whiskeringRight _).preimageIso
    (isoWhiskerRight
      (isoWhiskerLeft (injectiveToPlus X) (DerivedCategory.Plus.QCompιIso X.Modules))
        (onOpenDerived U) ≪≫
      isoWhiskerLeft (injectivePlus X).ι (onOpen U).mapDerivedCategoryFactors ≪≫
      isoWhiskerLeft (restrictInj U ⋙ injectiveToPlus U.toScheme)
        (DerivedCategory.Plus.QCompιIso U.toScheme.Modules).symm)

private abbrev restrictInputs {X : Scheme.{u}} (U : X.Opens) :=
  (onOpenDerived U).op.prod (restrictPlus U)

private abbrev restrictRepresentativeInputs {X : Scheme.{u}} (U : X.Opens) :=
  (onOpenComplex U).op.prod (restrictInj U)

private def restrictRepresentativeInputsIso {X : Scheme.{u}} (U : X.Opens) :
    homLocalization X ⋙ restrictInputs U ≅
      restrictRepresentativeInputs U ⋙ homLocalization U.toScheme :=
  NatIso.ofComponents (fun K =>
    (Iso.op ((onOpen U).mapDerivedCategoryFactors.app K.1.unop).symm).prod
      ((restrictInjectiveQIso U).app K.2)) (fun {K L} f => by
    apply Prod.ext
    · apply Quiver.Hom.unop_inj
      exact ((onOpen U).mapDerivedCategoryFactors.inv.naturality f.1.unop).symm
    · exact (restrictInjectiveQIso U).hom.naturality f.2)

private def unboundedOpenIsoOnModels {H : InternalMaps.{u}} (S : SignedModel H)
    {X : Scheme.{u}} (U : X.Opens) :
    homLocalization X ⋙ (derivedHomUnbounded S X ⋙ onOpenDerived U) ≅
      homLocalization X ⋙ (restrictInputs U ⋙ derivedHomUnbounded S U.toScheme) :=
  isoWhiskerRight (derivedHomUnboundedFactors S X) (onOpenDerived U) ≪≫
    isoWhiskerLeft (Functor.prod (𝟭 _) (injectivePlus X).ι)
      (isoWhiskerLeft (S.total X) (onOpen U).mapDerivedCategoryFactors ≪≫
        isoWhiskerRight (S.restrictIso U) DerivedCategory.Q) ≪≫
    isoWhiskerLeft (restrictRepresentativeInputs U) (derivedHomUnboundedFactors S U.toScheme).symm ≪≫
    isoWhiskerRight (restrictRepresentativeInputsIso U).symm (derivedHomUnbounded S U.toScheme)

private def unboundedOpenIso {H : InternalMaps.{u}} (S : SignedModel H)
    {X : Scheme.{u}} (U : X.Opens) :
    derivedHomUnbounded S X ⋙ onOpenDerived U ≅
      restrictInputs U ⋙ derivedHomUnbounded S U.toScheme :=
  (CategoryTheory.Localization.fullyFaithfulWhiskeringLeft (homLocalization X)
    (sheafHomProperty X) _).preimageIso (unboundedOpenIsoOnModels S U)

private theorem unboundedOpenIso_app {H : InternalMaps.{u}} (S : SignedModel H)
    {X : Scheme.{u}} (U : X.Opens) (A : Complex X) (I : InjectiveComplex X) :
    (unboundedOpenIso S U).hom.app ((homLocalization X).obj (op A, I)) =
      (unboundedOpenIsoOnModels S U).hom.app (op A, I) :=
  congrArg (fun t => t.app (op A, I))
    ((CategoryTheory.Localization.fullyFaithfulWhiskeringLeft (homLocalization X)
      (sheafHomProperty X) _).map_preimage (unboundedOpenIsoOnModels S U).hom)

private def boundedOpenIso {H : InternalMaps.{u}} (S : SignedModel H)
    {X : Scheme.{u}} (U : X.Opens) :
    (localizedModel S).rHom X ⋙ restrictPlus U ≅
      ((restrictBounded U).op.prod (restrictPlus U)) ⋙ (localizedModel S).rHom U.toScheme :=
  ((Functor.FullyFaithful.ofFullyFaithful DerivedCategory.Plus.ι).whiskeringRight _).preimageIso
    (isoWhiskerLeft (DerivedCategory.Bounded.ι.op.prod (𝟭 _)) (unboundedOpenIso S U))

private theorem boundedOpenIso_app {H : InternalMaps.{u}} (S : SignedModel H)
    {X : Scheme.{u}} (U : X.Opens)
    (K : (DerivedCategory.Bounded X.Modules)ᵒᵖ × DerivedCategory.Plus X.Modules) :
    DerivedCategory.Plus.ι.map ((boundedOpenIso S U).hom.app K) =
      (unboundedOpenIso S U).hom.app ((DerivedCategory.Bounded.ι.op.prod (𝟭 _)).obj K) :=
  by
    let F := (localizedModel S).rHom X ⋙ restrictPlus U
    let G := ((restrictBounded U).op.prod (restrictPlus U)) ⋙ (localizedModel S).rHom U.toScheme
    let e : F ⋙ DerivedCategory.Plus.ι ≅ G ⋙ DerivedCategory.Plus.ι :=
      isoWhiskerLeft (DerivedCategory.Bounded.ι.op.prod (𝟭 _)) (unboundedOpenIso S U)
    exact congrArg (fun t => t.app K)
      (((Functor.FullyFaithful.ofFullyFaithful DerivedCategory.Plus.ι).whiskeringRight _).map_preimage
        e.hom)


private theorem restrictInjectiveQIso_hom_app (U : X.Opens) (I : InjectiveComplex X) :
    DerivedCategory.Plus.ι.map ((restrictInjectiveQIso U).hom.app I) =
      (onOpenDerived U).map ((DerivedCategory.Plus.QCompιIso X.Modules).hom.app
        ⟨I.obj, I.property.1⟩) ≫
      (onOpen U).mapDerivedCategoryFactors.hom.app I.obj ≫
      (DerivedCategory.Plus.QCompιIso U.toScheme.Modules).inv.app
        ⟨((restrictInj U).obj I).obj, ((restrictInj U).obj I).property.1⟩ := by
  let e : (injectiveQ X ⋙ restrictPlus U) ⋙ DerivedCategory.Plus.ι ≅
      (restrictInj U ⋙ injectiveQ U.toScheme) ⋙ DerivedCategory.Plus.ι :=
    isoWhiskerRight
      (isoWhiskerLeft (injectiveToPlus X) (DerivedCategory.Plus.QCompιIso X.Modules))
        (onOpenDerived U) ≪≫
      isoWhiskerLeft (injectivePlus X).ι (onOpen U).mapDerivedCategoryFactors ≪≫
      isoWhiskerLeft (restrictInj U ⋙ injectiveToPlus U.toScheme)
        (DerivedCategory.Plus.QCompιIso U.toScheme.Modules).symm
  exact congrArg (fun t => t.app I)
    (((Functor.FullyFaithful.ofFullyFaithful DerivedCategory.Plus.ι).whiskeringRight _).map_preimage
      e.hom)

def derivedOpenComparison {H : InternalMaps.{u}} (S : SignedModel H) :
    OpenComparison (localizedModel S) where
  iso := boundedOpenIso S
  onRepresentatives {X} U h A I := by
    dsimp only
    apply Iso.ext
    let A' := (restrictBoundedComplex U).obj A
    let I' := (restrictInj U).obj I
    let K := (op ((boundedQ X).obj A), (injectiveQ X).obj I)
    let Krep := (op A.obj, I)
    let e := (restrictRepresentativeInputsIso U).app Krep
    let eA : (restrictBounded U).obj ((boundedQ X).obj A) ≅ (boundedQ U.toScheme).obj A' :=
      DerivedCategory.Bounded.ι.preimageIso ((onOpen U).mapDerivedCategoryFactors.app A.obj)
    let eI := (restrictInjectiveQIso U).app I
    let eI' : (restrictPlus U).obj ((injectiveQ X).obj I) ≅ (injectiveQ U.toScheme).obj I' :=
      DerivedCategory.Plus.ι.preimageIso
        ((onOpenDerived U).mapIso ((DerivedCategory.Plus.QCompιIso _).app
          ⟨I.obj, I.property.1⟩) ≪≫ (onOpen U).mapDerivedCategoryFactors.app I.obj ≪≫
          ((DerivedCategory.Plus.QCompιIso _).app ⟨I'.obj, I'.property.1⟩).symm)
    have heI : eI = eI' := by
      apply Iso.ext
      apply DerivedCategory.Plus.ι.map_injective
      change DerivedCategory.Plus.ι.map ((restrictInjectiveQIso U).hom.app I) = _
      rw [restrictInjectiveQIso_hom_app]
      simp only [eI', Functor.preimageIso, Functor.map_preimage]
      rfl
    have hmap :
        DerivedCategory.Plus.ι.map
          (((localizedModel S).rHom U.toScheme).map ((Iso.op eA.symm).prod eI).hom) =
        (derivedHomUnbounded S U.toScheme).map e.hom := by
      change (derivedHomUnbounded S U.toScheme).map
        (X := (restrictInputs U).obj ((homLocalization X).obj Krep))
        (Y := (homLocalization U.toScheme).obj ((restrictRepresentativeInputs U).obj Krep))
        (DerivedCategory.Bounded.ι.op.map (Iso.op eA.symm).hom, eI.hom) = _
      congr 1
      apply Prod.ext
      · apply Quiver.Hom.unop_inj
        change DerivedCategory.Bounded.ι.map eA.inv =
          (onOpen U).mapDerivedCategoryFactors.inv.app A.obj
        exact CategoryTheory.Functor.map_preimage _ _
      · rfl
    change ((DerivedCategory.Plus.ι.mapIso ((boundedOpenIso S U).app K)) ≪≫
        DerivedCategory.Plus.ι.mapIso
          (((localizedModel S).rHom U.toScheme).mapIso ((Iso.op eA.symm).prod eI')) ≪≫
        (localizedModel S).realize A' I').hom = _
    rw [← heI]
    change DerivedCategory.Plus.ι.map ((boundedOpenIso S U).hom.app K) ≫
        DerivedCategory.Plus.ι.map
          (((localizedModel S).rHom U.toScheme).map ((Iso.op eA.symm).prod eI).hom) ≫
        ((localizedModel S).realize A' I').hom =
      (onOpenDerived U).map (((localizedModel S).realize A I).hom) ≫
        (onOpen U).mapDerivedCategoryFactors.hom.app (totalObj S A.obj I.obj) ≫
        DerivedCategory.Q.map ((S.restrictIso U).hom.app (op A.obj, I.obj))
    rw [hmap, boundedOpenIso_app, realize_hom, realize_hom]
    change (unboundedOpenIso S U).hom.app ((homLocalization X).obj Krep) ≫ _ = _
    rw [unboundedOpenIso_app]
    simp only [unboundedOpenIsoOnModels, Iso.trans_hom, NatTrans.comp_app,
      isoWhiskerLeft_hom, isoWhiskerRight_hom, whiskerLeft_app, whiskerRight_app,
      Iso.symm_hom, Category.assoc]
    change _ ≫ _ ≫ _ ≫ (derivedHomUnboundedFactors S U.toScheme).inv.app (op A'.obj, I') ≫
        (derivedHomUnbounded S U.toScheme).map e.inv ≫
        (derivedHomUnbounded S U.toScheme).map e.hom ≫ _ = _
    rw [← CategoryTheory.Functor.map_comp_assoc, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id_app, Category.comp_id]
    rfl

end OpenRestriction


section UnitEvaluation

open LineBundleSpecs (HomOn homToSheaf internalHom unit)
open private homOn_ext from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

private theorem homToSheaf_bijective (A B : X.Modules) (U : X.Opens) :
    Function.Bijective (fun v : HomOn A B U => (homToSheaf A B).app (op U) v) := by
  letI := LineBundles.homSections X A B
  let ev := PresheafOfModules.evaluation X.ringCatSheaf.obj (op U)
  exact ConcreteCategory.bijective_of_isIso (ev.map (homToSheaf A B))

private theorem sheafHom_ext {M N : X.Modules} {f g : M ⟶ N}
    (h : ∀ (U : X.Opens) (x : Γ(M, U)), f.app U x = g.app U x) : f = g := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  exact ModuleCat.hom_ext (LinearMap.ext (h U.unop))

@[reassoc]
theorem internalMap_comp (H : InternalMaps.{u}) {A A' A'' B B' B'' : X.Modules}
    (a : A' ⟶ A) (a' : A'' ⟶ A') (b : B ⟶ B') (b' : B' ⟶ B'') :
    H.map a b ≫ H.map a' b' = H.map (a' ≫ a) (b ≫ b') := by
  apply sheafHom_ext
  intro U x
  obtain ⟨v, rfl⟩ := (homToSheaf_bijective A B U).surjective x
  obtain ⟨v', hv', happ'⟩ := H.app a b U v
  obtain ⟨v'', hv'', happ''⟩ := H.app a' b' U v'
  obtain ⟨w, hw, happw⟩ := H.app (a' ≫ a) (b ≫ b') U v
  change (H.map a' b').app U ((H.map a b).app U ((homToSheaf A B).app (op U) v)) =
    (H.map (a' ≫ a) (b ≫ b')).app U ((homToSheaf A B).app (op U) v)
  rw [hv', hv'', hw]
  congr 1
  apply homOn_ext
  intro V s
  rw [happ'', happ', happw]
  rfl

private theorem unitEvaluation_naturality {H : InternalMaps.{u}} {S : SignedModel H}
    (ev : Specs.SchemeFoundations.DerivedSheafHomCochains.UnitComparison S) {A B : Complex X} (f : A ⟶ B) :
    totalMap S (𝟙 (unitComplex X)) f ≫ (ev.iso B).hom = (ev.iso A).hom ≫ f := by
  apply HomologicalComplex.Hom.ext
  funext r
  apply sheafHom_ext
  intro U x
  let t : Triplet r := ⟨0, r, zero_add r⟩
  let e := (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (unit X)).inv
  let pA := S.π (unitComplex X) A t ≫ H.map e (𝟙 _)
  let pB := S.π (unitComplex X) B t ≫ H.map e (𝟙 _)
  let m := (totalMap S (𝟙 (unitComplex X)) f).f r
  obtain ⟨v, hv, heA⟩ := ev.component A r U x
  obtain ⟨w, hw, heB⟩ := ev.component B r U (m.app U x)
  have hm : m ≫ pB = pA ≫ H.map (𝟙 _) (f.f r) := by
    dsimp only [m, pA, pB]
    rw [← Category.assoc, S.map_degree (𝟙 (unitComplex X)) f r t]
    simp only [HomologicalComplex.id_f, Category.assoc, internalMap_comp,
      Category.id_comp, Category.comp_id]
    rfl
  have happ := congrArg (fun k => k.app U x) hm
  change pB.app U (m.app U x) = (H.map (𝟙 _) (f.f r)).app U (pA.app U x) at happ
  change pA.app U x = _ at hv
  change pB.app U (m.app U x) = _ at hw
  rw [hw, hv] at happ
  obtain ⟨v', hv', happ'⟩ := H.app (𝟙 _) (f.f r) U v
  rw [hv'] at happ
  have heq := (homToSheaf_bijective (unit X) (B.X r) U).injective happ
  change ((ev.iso B).hom.f r).app U (m.app U x) =
    (f.f r).app U (((ev.iso A).hom.f r).app U x)
  rw [heB, heA, heq, happ']
  rfl

private abbrev unitOnRepresentatives {H : InternalMaps.{u}} (S : SignedModel H) (X : Scheme.{u}) :=
  CategoryTheory.Prod.sectR (op (unitComplex X)) _ ⋙ representativeHom S X

private def unitEvaluationIso {H : InternalMaps.{u}} {S : SignedModel H}
    (ev : Specs.SchemeFoundations.DerivedSheafHomCochains.UnitComparison S) (X : Scheme.{u}) :
    unitOnRepresentatives S X ≅ (injectivePlus X).ι ⋙ DerivedCategory.Q :=
  NatIso.ofComponents (fun I => DerivedCategory.Q.mapIso (ev.iso I.obj)) (fun {I J} f => by
    change DerivedCategory.Q.map (totalMap S (𝟙 (unitComplex X)) f.hom) ≫
      DerivedCategory.Q.map (ev.iso J.obj).hom =
      DerivedCategory.Q.map (ev.iso I.obj).hom ≫ DerivedCategory.Q.map f.hom
    rw [← Functor.map_comp, ← Functor.map_comp, unitEvaluation_naturality])

private def unitDerivedIsoOnModels {H : InternalMaps.{u}} {S : SignedModel H}
    (ev : Specs.SchemeFoundations.DerivedSheafHomCochains.UnitComparison S) (X : Scheme.{u}) :
    injectiveQ X ⋙ ((localizedModel S).second ((boundedQ X).obj (unitBounded X)) ⋙
      DerivedCategory.Plus.ι) ≅ injectiveQ X ⋙ DerivedCategory.Plus.ι :=
  by
    let F := injectiveQ X ⋙ ((localizedModel S).second ((boundedQ X).obj (unitBounded X)) ⋙
      DerivedCategory.Plus.ι)
    let G := CategoryTheory.Prod.sectR (op (unitComplex X)) _ ⋙
      (homLocalization X ⋙ derivedHomUnbounded S X)
    let e : F ≅ G := NatIso.ofComponents (fun _ => Iso.refl _) (fun {I J} f => by
      let K := (op (DerivedCategory.Q.obj (unitComplex X)), (injectiveQ X).obj I)
      let L := (op (DerivedCategory.Q.obj (unitComplex X)), (injectiveQ X).obj J)
      change (derivedHomUnbounded S X).map (X := K) (Y := L)
        (𝟙 _, (injectiveQ X).map f) ≫ 𝟙 _ =
        𝟙 _ ≫ (derivedHomUnbounded S X).map (X := K) (Y := L)
          (DerivedCategory.Q.op.map (𝟙 (op (unitComplex X))), (injectiveQ X).map f)
      rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
      rfl)
    exact e ≪≫ isoWhiskerLeft (CategoryTheory.Prod.sectR (op (unitComplex X)) _)
        (derivedHomUnboundedFactors S X) ≪≫
      unitEvaluationIso ev X ≪≫
      isoWhiskerLeft ((injectivePlus X).ιOfLE (fun _ h => h.1))
        (DerivedCategory.Plus.QCompιIso X.Modules).symm

private def unitDerivedIsoAmbient {H : InternalMaps.{u}} {S : SignedModel H}
    (ev : Specs.SchemeFoundations.DerivedSheafHomCochains.UnitComparison S) (X : Scheme.{u}) :
    (localizedModel S).second ((boundedQ X).obj (unitBounded X)) ⋙ DerivedCategory.Plus.ι ≅
      DerivedCategory.Plus.ι :=
  (CategoryTheory.Localization.fullyFaithfulWhiskeringLeft (injectiveQ X)
    (injectiveHomProperty X) _).preimageIso (unitDerivedIsoOnModels ev X)

private def unitDerivedIso {H : InternalMaps.{u}} {S : SignedModel H}
    (ev : Specs.SchemeFoundations.DerivedSheafHomCochains.UnitComparison S) (X : Scheme.{u}) :
    (localizedModel S).second ((boundedQ X).obj (unitBounded X)) ≅ 𝟭 _ :=
  ((Functor.FullyFaithful.ofFullyFaithful DerivedCategory.Plus.ι).whiskeringRight _).preimageIso
    (unitDerivedIsoAmbient ev X)


def derivedUnitComparison {H : InternalMaps.{u}} {S : SignedModel H}
    (ev : Specs.SchemeFoundations.DerivedSheafHomCochains.UnitComparison S) :
    Specs.SchemeFoundations.DerivedSheafHomLocalizedModels.UnitComparison (localizedModel S) ev where
  iso := unitDerivedIso ev
  onRepresentatives {X} I := by
    apply Iso.ext
    let F := (localizedModel S).second ((boundedQ X).obj (unitBounded X))
    let M := (injectiveQ X).obj I
    let e : F ⋙ DerivedCategory.Plus.ι ≅ (𝟭 (DerivedCategory.Plus X.Modules)) ⋙
      DerivedCategory.Plus.ι := unitDerivedIsoAmbient ev X
    have h := congrArg (fun t => t.app M)
      (((Functor.FullyFaithful.ofFullyFaithful DerivedCategory.Plus.ι).whiskeringRight _).map_preimage
        e.hom)
    change DerivedCategory.Plus.ι.map ((unitDerivedIso ev X).hom.app M) =
      (unitDerivedIsoAmbient ev X).hom.app M at h
    have h' := congrArg (fun t => t.app I)
      ((CategoryTheory.Localization.fullyFaithfulWhiskeringLeft (injectiveQ X)
        (injectiveHomProperty X) _).map_preimage (unitDerivedIsoOnModels ev X).hom)
    change (unitDerivedIsoAmbient ev X).hom.app M =
      (unitDerivedIsoOnModels ev X).hom.app I at h'
    change DerivedCategory.Plus.ι.map ((unitDerivedIso ev X).hom.app M) ≫
      (DerivedCategory.Plus.QCompιIso X.Modules).hom.app ⟨I.obj, I.property.1⟩ =
      ((localizedModel S).realize (unitBounded X) I).hom ≫
        DerivedCategory.Q.map (ev.iso I.obj).hom
    rw [h, h', realize_hom]
    simp only [unitDerivedIsoOnModels, Iso.trans_hom, NatTrans.comp_app,
      isoWhiskerLeft_hom, whiskerLeft_app, NatIso.ofComponents_hom_app, Iso.refl_hom,
      Category.id_comp, Category.assoc, Iso.symm_hom]
    change _ ≫ _ ≫ (DerivedCategory.Plus.QCompιIso X.Modules).inv.app ⟨I.obj, I.property.1⟩ ≫
      (DerivedCategory.Plus.QCompιIso X.Modules).hom.app ⟨I.obj, I.property.1⟩ = _
    rw [Iso.inv_hom_id_app]
    simp only [Category.comp_id]
    rfl

end UnitEvaluation


section CochainShifts

open LineBundleSpecs (internalHom)

private theorem signedDegree_ext {H : InternalMaps.{u}} (S : SignedModel H)
    (A B : Complex X) {r : ℤ} {P : X.Modules}
    {f g : P ⟶ (totalObj S A B).X r}
    (h : ∀ t : Triplet r, f ≫ S.π A B t = g ≫ S.π A B t) : f = g := by
  rw [← cancel_mono (S.degreeIso A B r).hom]
  apply Pi.hom_ext
  intro t
  simpa only [Category.assoc] using h t

@[reassoc]
private theorem signedMap_π {H : InternalMaps.{u}} (S : SignedModel H)
    {A B A' B' : Complex X} (f : A' ⟶ A) (g : B ⟶ B') (r : ℤ) (t : Triplet r) :
    (totalMap S f g).f r ≫ S.π A' B' t = S.π A B t ≫ H.map (f.f t.p) (g.f t.q) :=
  S.map_degree f g r t

@[reassoc]
private theorem rightShift_π {H : InternalMaps.{u}} {S : SignedModel H}
    (sh : ShiftComparisons S) (A B : Complex X) (a r : ℤ) (t : Triplet r) :
    (sh.right A B a).hom.f r ≫ S.π A (B⟦a⟧) t =
      S.π A B (r := r + a) ⟨t.p, t.q + a, by have := t.hpq; omega⟩ ≫ H.map (𝟙 _) (𝟙 _) := by
  exact (sh.right_component A B a r t).trans (by
    rw [show ((totalObj S A B).shiftFunctorObjXIso a r (r + a) rfl).hom = 𝟙 _ from rfl,
      show (B.shiftFunctorObjXIso a t.q (t.q + a) rfl).inv = 𝟙 _ from rfl, Category.id_comp])

@[reassoc]
private theorem leftShift_π {H : InternalMaps.{u}} {S : SignedModel H}
    (sh : ShiftComparisons S) (A B : Complex X) (a r : ℤ) (t : Triplet r) :
    (sh.left A B a).hom.f r ≫ S.π (A⟦a⟧) B t =
      (a * r + (a * (a - 1)) / 2).negOnePow •
        (S.π A B (r := r + -a) ⟨t.p + a, t.q, by have := t.hpq; omega⟩ ≫ H.map (𝟙 _) (𝟙 _)) := by
  exact (sh.left_component A B a r t).trans (by
    rw [show ((totalObj S A B).shiftFunctorObjXIso (-a) r (r + -a) rfl).hom = 𝟙 _ from rfl,
      show (A.shiftFunctorObjXIso a t.p (t.p + a) rfl).hom = 𝟙 _ from rfl, Category.id_comp]
    rfl)

private theorem rightShift_naturality {H : InternalMaps.{u}} {S : SignedModel H}
    (sh : ShiftComparisons S) {A B A' B' : Complex X}
    (f : A' ⟶ A) (g : B ⟶ B') (a : ℤ) :
    (totalMap S f g)⟦a⟧' ≫ (sh.right A' B' a).hom =
      (sh.right A B a).hom ≫ totalMap S f (g⟦a⟧') := by
  apply HomologicalComplex.Hom.ext
  funext r
  apply signedDegree_ext S A' (B'⟦a⟧)
  intro t
  change ((totalMap S f g)⟦a⟧').f r ≫ (sh.right A' B' a).hom.f r ≫ S.π A' (B'⟦a⟧) t =
      (sh.right A B a).hom.f r ≫ (totalMap S f (g⟦a⟧')).f r ≫ S.π A' (B'⟦a⟧) t
  let t' : Triplet (r + a) := ⟨t.p, t.q + a, by have := t.hpq; omega⟩
  rw [rightShift_π sh A' B' a r t, CochainComplex.shiftFunctor_map_f',
    ← Category.assoc _ (S.π A' B' t'), signedMap_π S f g _ t',
    signedMap_π S f (g⟦a⟧') r t, ← Category.assoc _ (S.π A (B⟦a⟧) t),
    rightShift_π sh A B a r t]
  simp only [CochainComplex.shiftFunctor_map_f', Category.assoc, internalMap_comp, t',
    Category.comp_id, Category.id_comp]

private theorem leftShift_naturality {H : InternalMaps.{u}} {S : SignedModel H}
    (sh : ShiftComparisons S) {A B A' B' : Complex X}
    (f : A' ⟶ A) (g : B ⟶ B') (a : ℤ) :
    (totalMap S f g)⟦-a⟧' ≫ (sh.left A' B' a).hom =
      (sh.left A B a).hom ≫ totalMap S (f⟦a⟧') g := by
  apply HomologicalComplex.Hom.ext
  funext r
  apply signedDegree_ext S (A'⟦a⟧) B'
  intro t
  change ((totalMap S f g)⟦-a⟧').f r ≫ (sh.left A' B' a).hom.f r ≫ S.π (A'⟦a⟧) B' t =
      (sh.left A B a).hom.f r ≫ (totalMap S (f⟦a⟧') g).f r ≫ S.π (A'⟦a⟧) B' t
  let t' : Triplet (r + -a) := ⟨t.p + a, t.q, by have := t.hpq; omega⟩
  rw [leftShift_π sh A' B' a r t, CochainComplex.shiftFunctor_map_f',
    Linear.comp_units_smul, ← Category.assoc _ (S.π A' B' t'), signedMap_π S f g _ t',
    signedMap_π S (f⟦a⟧') g r t, ← Category.assoc _ (S.π (A⟦a⟧) B t),
    leftShift_π sh A B a r t, Linear.units_smul_comp]
  simp only [CochainComplex.shiftFunctor_map_f', Category.assoc, internalMap_comp, t',
    Category.comp_id, Category.id_comp]

end CochainShifts


section InternalHomLaws

open private homOn_ext from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open LineBundleSpecs (HomOn homToSheaf internalHom)

@[simp]
theorem internalMap_id (H : InternalMaps.{u}) (A B : X.Modules) :
    H.map (𝟙 A) (𝟙 B) = 𝟙 (internalHom A B) := by
  apply sheafHom_ext
  intro U x
  obtain ⟨v, rfl⟩ := (homToSheaf_bijective A B U).surjective x
  obtain ⟨w, hw, h⟩ := H.app (𝟙 A) (𝟙 B) U v
  change (H.map (𝟙 A) (𝟙 B)).app U ((homToSheaf A B).app (op U) v) = _
  rw [hw]
  have hwv : w = v := homOn_ext fun V s => h V s
  rw [hwv]
  rfl

@[simp]
theorem internalMap_zero (H : InternalMaps.{u}) {A A' B B' : X.Modules}
    (a : A' ⟶ A) : H.map a (0 : B ⟶ B') = 0 := by
  apply sheafHom_ext
  intro U x
  obtain ⟨v, rfl⟩ := (homToSheaf_bijective A B U).surjective x
  obtain ⟨w, hw, h⟩ := H.app a (0 : B ⟶ B') U v
  rw [hw]
  have hw0 : w = 0 := homOn_ext fun V s => h V s
  rw [hw0]
  exact map_zero ((homToSheaf A' B').app (op U)).hom

@[simp]
theorem internalMap_neg (H : InternalMaps.{u}) {A A' B B' : X.Modules}
    (a : A' ⟶ A) (b : B ⟶ B') : H.map a (-b) = -H.map a b := by
  apply sheafHom_ext
  intro U x
  obtain ⟨v, rfl⟩ := (homToSheaf_bijective A B U).surjective x
  obtain ⟨w, hw, h⟩ := H.app a b U v
  obtain ⟨w', hw', h'⟩ := H.app a (-b) U v
  have hww : w' = -w := by
    apply homOn_ext
    intro V s
    rw [h']
    change -(b.app V.left (v.val.apply V (a.app V.left s))) = -(w.val.apply V s)
    rw [h]
  change (H.map a (-b)).app U ((homToSheaf A B).app (op U) v) =
    -((H.map a b).app U ((homToSheaf A B).app (op U) v))
  rw [hw', hw, hww]
  exact map_neg ((homToSheaf A' B').app (op U)).hom w

theorem internalMap_add (H : InternalMaps.{u}) {A A' B B' : X.Modules}
    (a : A' ⟶ A) (b c : B ⟶ B') : H.map a (b + c) = H.map a b + H.map a c := by
  apply sheafHom_ext
  intro U x
  obtain ⟨v, rfl⟩ := (homToSheaf_bijective A B U).surjective x
  obtain ⟨w, hw, h⟩ := H.app a b U v
  obtain ⟨y, hy, j⟩ := H.app a c U v
  obtain ⟨w', hw', h'⟩ := H.app a (b + c) U v
  have hww : w' = w + y := by
    apply homOn_ext
    intro V s
    rw [h']
    change b.app V.left (v.val.apply V (a.app V.left s)) +
      c.app V.left (v.val.apply V (a.app V.left s)) = w.val.apply V s + y.val.apply V s
    rw [h, j]
  change (H.map a (b + c)).app U ((homToSheaf A B).app (op U) v) =
    (H.map a b).app U ((homToSheaf A B).app (op U) v) +
      (H.map a c).app U ((homToSheaf A B).app (op U) v)
  rw [hw', hw, hy, hww]
  exact map_add ((homToSheaf A' B').app (op U)).hom w y


theorem internalMap_left_zero (H : InternalMaps.{u}) {A A' B B' : X.Modules}
    (b : B ⟶ B') : H.map (0 : A' ⟶ A) b = 0 := by
  apply sheafHom_ext
  intro U x
  obtain ⟨v, rfl⟩ := (homToSheaf_bijective A B U).surjective x
  obtain ⟨w, hw, happ⟩ := H.app (0 : A' ⟶ A) b U v
  rw [hw]
  have hw0 : w = 0 := by
    apply homOn_ext
    intro V s
    rw [happ]
    change b.app V.left ((v.val.app (op V)) 0) = 0
    rw [map_zero, map_zero]
  rw [hw0]
  exact map_zero ((homToSheaf A' B').app (op U)).hom

theorem internalMap_left_add (H : InternalMaps.{u}) {A A' B B' : X.Modules}
    (a a' : A' ⟶ A) (b : B ⟶ B') : H.map (a + a') b = H.map a b + H.map a' b := by
  apply sheafHom_ext
  intro U x
  obtain ⟨v, rfl⟩ := (homToSheaf_bijective A B U).surjective x
  obtain ⟨w, hw, h⟩ := H.app a b U v
  obtain ⟨y, hy, j⟩ := H.app a' b U v
  obtain ⟨z, hz, k⟩ := H.app (a + a') b U v
  have hzw : z = w + y := by
    apply homOn_ext
    intro V s
    rw [k]
    change b.app V.left ((v.val.app (op V)) (a.app V.left s + a'.app V.left s)) =
      w.val.apply V s + y.val.apply V s
    rw [_root_.map_add, _root_.map_add, h, j]
  change (H.map (a + a') b).app U ((homToSheaf A B).app (op U) v) =
    (H.map a b).app U ((homToSheaf A B).app (op U) v) +
      (H.map a' b).app U ((homToSheaf A B).app (op U) v)
  rw [hz, hw, hy, hzw]
  exact map_add ((homToSheaf A' B').app (op U)).hom w y

theorem internalMap_left_neg (H : InternalMaps.{u}) {A A' B B' : X.Modules}
    (a : A' ⟶ A) (b : B ⟶ B') : H.map (-a) b = -H.map a b := by
  have h := internalMap_left_add H (-a) a b
  rw [neg_add_cancel, internalMap_left_zero] at h
  calc
    H.map (-a) b = (H.map (-a) b + H.map a b) - H.map a b := by abel
    _ = -H.map a b := by rw [← h, zero_sub]

theorem internalMapLaws : internalMapLawsType.{u} :=
  fun H => ⟨internalMap_id H, internalMap_comp H, internalMap_zero H,
    internalMap_left_zero H, internalMap_neg H, internalMap_left_neg H,
    internalMap_add H, internalMap_left_add H⟩

end InternalHomLaws

section ShiftCoherence

open LineBundleSpecs (internalHom)

private theorem signedDegree_transport {H : InternalMaps.{u}} (S : SignedModel H)
    (A B : Complex X) {r s p q p' q' : ℤ}
    (hrs : r = s) (hpp : p = p') (hqq : q = q')
    (hr : p + r = q) (hs : p' + s = q') :
    ((totalObj S A B).XIsoOfEq hrs).hom ≫ S.π A B ⟨p', q', hs⟩ =
      S.π A B ⟨p, q, hr⟩ ≫ H.map (A.XIsoOfEq hpp).inv (B.XIsoOfEq hqq).hom := by
  subst s p' q'
  rw [HomologicalComplex.XIsoOfEq_rfl, HomologicalComplex.XIsoOfEq_rfl,
    HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Iso.refl_hom, Iso.refl_inv,
    internalMap_id, Category.id_comp, Category.comp_id]

private theorem leftShift_sign_add (a b r : ℤ) :
    (b * r + b * (b - 1) / 2).negOnePow *
        (a * (r - b) + a * (a - 1) / 2).negOnePow =
      ((a + b) * r + (a + b) * (a + b - 1) / 2).negOnePow := by
  have h (n : ℤ) : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
    have := Int.emod_eq_zero_of_dvd n.even_mul_pred_self.two_dvd
    omega
  rw [← Int.negOnePow_add, Int.negOnePow_eq_iff]
  refine ⟨- (a * b), ?_⟩
  nlinarith [h a, h b, h (a + b)]

private def signedSecondShiftIso {H : InternalMaps.{u}} {S : SignedModel H}
    (sh : ShiftComparisons S) (A : Complex X) (a : ℤ) :
    shiftFunctor (Complex X) a ⋙ signedSecond S A ≅
      signedSecond S A ⋙ shiftFunctor (Complex X) a :=
  (NatIso.ofComponents (fun B => sh.right A B a) (fun f =>
    rightShift_naturality sh (𝟙 A) f a)).symm

private def signedFirstShiftIso {H : InternalMaps.{u}} {S : SignedModel H}
    (sh : ShiftComparisons S) (B : Complex X) (a : ℤ) :
    shiftFunctor (Complex X)ᵒᵖ a ⋙ signedFirst S B ≅
      signedFirst S B ⋙ shiftFunctor (Complex X) a :=
  let F := signedFirst S B
  let e : F ⋙ shiftFunctor (Complex X) (- -a) ≅ (shiftFunctor (Complex X) (-a)).op ⋙ F :=
    NatIso.ofComponents (fun A => sh.left A.unop B (-a))
      (fun f => leftShift_naturality sh f.unop (𝟙 B) (-a))
  (isoWhiskerLeft F (eqToIso (congrArg (shiftFunctor (Complex X)) (Int.neg_neg a).symm)) ≪≫
    e ≪≫ isoWhiskerRight ((shiftFunctorOpIso (Complex X) a (-a) (by omega)).symm) F).symm


private theorem rightShift_zero {H : InternalMaps.{u}} {S : SignedModel H}
    (sh : ShiftComparisons S) (A B : Complex X) :
    (sh.right A B 0).hom =
      (shiftFunctorZero (Complex X) ℤ).hom.app (totalObj S A B) ≫
        totalMap S (𝟙 A) ((shiftFunctorZero (Complex X) ℤ).inv.app B) := by
  apply HomologicalComplex.Hom.ext
  funext r
  apply signedDegree_ext S A (B⟦(0 : ℤ)⟧)
  intro t
  change (sh.right A B 0).hom.f r ≫ S.π A (B⟦(0 : ℤ)⟧) t =
    ((shiftFunctorZero (Complex X) ℤ).hom.app (totalObj S A B)).f r ≫
      (totalMap S (𝟙 A) ((shiftFunctorZero (Complex X) ℤ).inv.app B)).f r ≫
        S.π A (B⟦(0 : ℤ)⟧) t
  rw [rightShift_π sh A B 0 r t, signedMap_π S (𝟙 A) _ r t,
    HomologicalComplex.id_f, CochainComplex.shiftFunctorZero_inv_app_f,
    CochainComplex.shiftFunctorZero_hom_app_f]
  erw [← Category.assoc _ (S.π A B t),
    signedDegree_transport S A B (add_zero r) rfl (add_zero t.q)
      (show t.p + (r + 0) = t.q + 0 by have := t.hpq; omega) t.hpq]
  simp only [Category.assoc, internalMap_comp, HomologicalComplex.XIsoOfEq_hom_comp_XIsoOfEq_hom,
    HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Iso.refl_inv, Category.comp_id]

private theorem rightShift_add {H : InternalMaps.{u}} {S : SignedModel H}
    (sh : ShiftComparisons S) (A B : Complex X) (a b : ℤ) :
    (sh.right A B (a + b)).hom =
      (shiftFunctorAdd (Complex X) a b).hom.app (totalObj S A B) ≫
        (sh.right A B a).hom⟦b⟧' ≫ (sh.right A (B⟦a⟧) b).hom ≫
          totalMap S (𝟙 A) ((shiftFunctorAdd (Complex X) a b).inv.app B) := by
  apply HomologicalComplex.Hom.ext
  funext r
  apply signedDegree_ext S A (B⟦a + b⟧)
  intro t
  let T := totalObj S A B
  let B' := (B⟦a⟧)⟦b⟧
  let f := (shiftFunctorAdd (Complex X) a b).inv.app B
  let t' : Triplet (r + b) := ⟨t.p, t.q + b, by have := t.hpq; omega⟩
  let t'' : Triplet ((r + b) + a) := ⟨t.p, (t.q + b) + a, by have := t.hpq; omega⟩
  change (sh.right A B (a + b)).hom.f r ≫ S.π A (B⟦a + b⟧) t =
    ((((shiftFunctorAdd (Complex X) a b).hom.app T).f r ≫
      ((sh.right A B a).hom⟦b⟧').f r ≫ (sh.right A (B⟦a⟧) b).hom.f r ≫
        (totalMap S (𝟙 A) f).f r)) ≫ S.π A (B⟦a + b⟧) t
  rw [rightShift_π sh A B (a + b) r t]
  simp only [Category.assoc]
  rw [signedMap_π S (𝟙 A) f r t]
  erw [← Category.assoc _ (S.π A B' t), rightShift_π sh A (B⟦a⟧) b r t,
    CochainComplex.shiftFunctor_map_f']
  change _ = _ ≫ (sh.right A B a).hom.f (r + b) ≫
    (S.π A (B⟦a⟧) t' ≫ H.map (𝟙 _) (𝟙 _)) ≫ H.map _ _
  rw [Category.assoc (S.π A (B⟦a⟧) t'),
    ← Category.assoc ((sh.right A B a).hom.f (r + b)) (S.π A (B⟦a⟧) t'),
    rightShift_π sh A B a (r + b) t', Category.assoc,
    CochainComplex.shiftFunctorAdd_hom_app_f]
  rw [← Category.assoc _ (S.π A B t''),
    signedDegree_transport S A B (by omega) rfl (by dsimp [t'']; omega)
      (show t.p + (r + (a + b)) = t.q + (a + b) by have := t.hpq; omega) t''.hpq,
    HomologicalComplex.id_f]
  dsimp only [f]
  rw [CochainComplex.shiftFunctorAdd_inv_app_f]
  simp only [Category.assoc, internalMap_id, Category.id_comp, Category.comp_id,
    internalMap_comp, HomologicalComplex.XIsoOfEq_hom_comp_XIsoOfEq_hom,
    HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Iso.refl_inv]


private theorem leftShift_zero {H : InternalMaps.{u}} {S : SignedModel H}
    (sh : ShiftComparisons S) (A B : Complex X) :
    (sh.left A B 0).hom =
      (shiftFunctorZero (Complex X) ℤ).hom.app (totalObj S A B) ≫
        totalMap S ((shiftFunctorZero (Complex X) ℤ).hom.app A) (𝟙 B) := by
  apply HomologicalComplex.Hom.ext
  funext r
  apply signedDegree_ext S (A⟦(0 : ℤ)⟧) B
  intro t
  change (sh.left A B 0).hom.f r ≫ S.π (A⟦(0 : ℤ)⟧) B t =
    ((shiftFunctorZero (Complex X) ℤ).hom.app (totalObj S A B)).f r ≫
      (totalMap S ((shiftFunctorZero (Complex X) ℤ).hom.app A) (𝟙 B)).f r ≫
        S.π (A⟦(0 : ℤ)⟧) B t
  rw [leftShift_π sh A B 0 r t, signedMap_π S _ (𝟙 B) r t,
    HomologicalComplex.id_f, CochainComplex.shiftFunctorZero_hom_app_f,
    CochainComplex.shiftFunctorZero_hom_app_f]
  erw [← Category.assoc _ (S.π A B t),
    signedDegree_transport S A B (add_zero r) (add_zero t.p) rfl
      (show (t.p + 0) + (r + 0) = t.q by have := t.hpq; omega) t.hpq]
  simp only [Category.assoc, internalMap_comp, Category.comp_id,
    HomologicalComplex.XIsoOfEq_hom_comp_XIsoOfEq_inv,
    HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom,
    zero_mul, Int.zero_ediv, add_zero, Int.negOnePow_zero, one_smul]
  rfl

private theorem leftShift_add {H : InternalMaps.{u}} {S : SignedModel H}
    (sh : ShiftComparisons S) (A B : Complex X) (a b : ℤ) :
    (sh.left A B (a + b)).hom =
      (shiftFunctorAdd' (Complex X) (-a) (-b) (-(a + b)) (by omega)).hom.app
          (totalObj S A B) ≫
        (sh.left A B a).hom⟦-b⟧' ≫ (sh.left (A⟦a⟧) B b).hom ≫
          totalMap S ((shiftFunctorAdd (Complex X) a b).hom.app A) (𝟙 B) := by
  apply HomologicalComplex.Hom.ext
  funext r
  apply signedDegree_ext S (A⟦a + b⟧) B
  intro t
  let T := totalObj S A B
  let A' := (A⟦a⟧)⟦b⟧
  let f := (shiftFunctorAdd (Complex X) a b).hom.app A
  let t' : Triplet (r + -b) := ⟨t.p + b, t.q, by have := t.hpq; omega⟩
  let t'' : Triplet ((r + -b) + -a) := ⟨(t.p + b) + a, t.q, by have := t.hpq; omega⟩
  change (sh.left A B (a + b)).hom.f r ≫ S.π (A⟦a + b⟧) B t =
    (((shiftFunctorAdd' (Complex X) (-a) (-b) (-(a + b)) (by omega)).hom.app T).f r ≫
      ((sh.left A B a).hom⟦-b⟧').f r ≫ (sh.left (A⟦a⟧) B b).hom.f r ≫
        (totalMap S f (𝟙 B)).f r) ≫ S.π (A⟦a + b⟧) B t
  rw [leftShift_π sh A B (a + b) r t]
  simp only [Category.assoc]
  rw [signedMap_π S f (𝟙 B) r t]
  erw [← Category.assoc _ (S.π A' B t), leftShift_π sh (A⟦a⟧) B b r t,
    CochainComplex.shiftFunctor_map_f']
  change _ = _ ≫ (sh.left A B a).hom.f (r + -b) ≫
    ((b * r + b * (b - 1) / 2).negOnePow •
      (S.π (A⟦a⟧) B t' ≫ H.map (𝟙 _) (𝟙 _))) ≫ H.map _ _
  rw [Linear.units_smul_comp, Linear.comp_units_smul, Linear.comp_units_smul,
    Category.assoc (S.π (A⟦a⟧) B t'),
    ← Category.assoc ((sh.left A B a).hom.f (r + -b)) (S.π (A⟦a⟧) B t'),
    leftShift_π sh A B a (r + -b) t', Linear.units_smul_comp, Linear.comp_units_smul,
    Category.assoc, CochainComplex.shiftFunctorAdd'_hom_app_f']
  rw [← Category.assoc _ (S.π A B t''),
    signedDegree_transport S A B (by omega) (by dsimp [t'']; omega) rfl
      (show (t.p + (a + b)) + (r + -(a + b)) = t.q by have := t.hpq; omega) t''.hpq,
    HomologicalComplex.id_f]
  dsimp only [f]
  rw [CochainComplex.shiftFunctorAdd_hom_app_f]
  simp only [Category.assoc, internalMap_id, Category.id_comp, Category.comp_id,
    internalMap_comp, HomologicalComplex.XIsoOfEq_hom_comp_XIsoOfEq_inv,
    HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, smul_smul]
  have hs : (b * r + b * (b - 1) / 2).negOnePow *
      (a * (r + -b) + a * (a - 1) / 2).negOnePow =
        ((a + b) * r + (a + b) * (a + b - 1) / 2).negOnePow := leftShift_sign_add a b r
  rw [hs]

@[instance_reducible]
def signedSecondCommShift {H : InternalMaps.{u}} {S : SignedModel H}
    (sh : ShiftComparisons S) (A : Complex X) : (signedSecond S A).CommShift ℤ where
  commShiftIso := signedSecondShiftIso sh A
  commShiftIso_zero := by
    apply Iso.ext_inv
    apply NatTrans.ext
    funext B
    rw [Functor.CommShift.isoZero_inv_app]
    exact rightShift_zero sh A B
  commShiftIso_add a b := by
    apply Iso.ext_inv
    apply NatTrans.ext
    funext B
    rw [Functor.CommShift.isoAdd_inv_app]
    exact rightShift_add sh A B a b


private theorem leftShift_add' {H : InternalMaps.{u}} {S : SignedModel H}
    (sh : ShiftComparisons S) (A B : Complex X) (a b c : ℤ) (hc : a + b = c) :
    (sh.left A B c).hom =
      (shiftFunctorAdd' (Complex X) (-a) (-b) (-c) (by omega)).hom.app
          (totalObj S A B) ≫
        (sh.left A B a).hom⟦-b⟧' ≫ (sh.left (A⟦a⟧) B b).hom ≫
          totalMap S ((shiftFunctorAdd' (Complex X) a b c hc).hom.app A) (𝟙 B) := by
  subst c
  rw [shiftFunctorAdd'_eq_shiftFunctorAdd]
  exact leftShift_add sh A B a b

private theorem signedFirstShiftIso_inv_app {H : InternalMaps.{u}} {S : SignedModel H}
    (sh : ShiftComparisons S) (B : Complex X) (a : ℤ) (A : (Complex X)ᵒᵖ) :
    (signedFirstShiftIso sh B a).inv.app A =
      eqToHom (congrArg (fun m : ℤ => (totalObj S A.unop B)⟦m⟧) (Int.neg_neg a).symm) ≫
        (sh.left A.unop B (-a)).hom := by
  simp only [signedFirstShiftIso, Iso.symm_inv, Iso.trans_hom, NatTrans.comp_app,
    isoWhiskerLeft_hom, isoWhiskerRight_hom, whiskerLeft_app, whiskerRight_app, eqToIso.hom,
    NatIso.ofComponents_hom_app, Iso.symm_hom]
  have h : (shiftFunctorOpIso (Complex X) a (-a) (by omega)).inv.app A = 𝟙 _ := rfl
  erw [h, CategoryTheory.Functor.map_id, Category.comp_id]
  rw [eqToHom_app]

@[reassoc]
private theorem shiftAdd_transport {C : Type*} [Category* C] [HasShift C ℤ]
    (K L : C) (a b a' b' c' : ℤ) (ha : a = a') (hb : b = b') (hc : a + b = c')
    (f : K⟦a'⟧ ⟶ L) :
    eqToHom (congrArg (fun m => K⟦m⟧) hc) ≫
        (shiftFunctorAdd' C a' b' c' (by omega)).hom.app K ≫ (shiftFunctor C b').map f =
      (shiftFunctorAdd C a b).hom.app K ≫
        (shiftFunctor C b).map (eqToHom (congrArg (fun m => K⟦m⟧) ha) ≫ f) ≫
          eqToHom (congrArg (fun m => L⟦m⟧) hb) := by
  subst a' b' c'
  rw [shiftFunctorAdd'_eq_shiftFunctorAdd]
  simp

@[instance_reducible]
def signedFirstCommShift {H : InternalMaps.{u}} {S : SignedModel H}
    (sh : ShiftComparisons S) (B : Complex X) : (signedFirst S B).CommShift ℤ where
  commShiftIso := signedFirstShiftIso sh B
  commShiftIso_zero := by
    apply Iso.ext_inv
    apply NatTrans.ext
    funext A
    rw [Functor.CommShift.isoZero_inv_app, signedFirstShiftIso_inv_app,
      shiftFunctorZero_op_inv_app, CategoryTheory.Functor.map_comp]
    have h : (shiftFunctorOpIso (Complex X) 0 0 (zero_add 0)).inv.app A = 𝟙 _ := rfl
    erw [h, CategoryTheory.Functor.map_id, Category.comp_id]
    change 𝟙 _ ≫ (sh.left A.unop B 0).hom = _
    rw [Category.id_comp]
    exact leftShift_zero sh A.unop B
  commShiftIso_add a b := by
    apply Iso.ext_inv
    apply NatTrans.ext
    funext A
    rw [Functor.CommShift.isoAdd_inv_app, signedFirstShiftIso_inv_app,
      signedFirstShiftIso_inv_app, signedFirstShiftIso_inv_app]
    have h := shiftFunctorAdd'_op_inv_app A a b (a + b) rfl (-a) (-b) (-(a + b))
        (by omega) (by omega) (by omega)
    rw [shiftFunctorAdd'_eq_shiftFunctorAdd] at h
    erw [h, leftShift_add' sh A.unop B (-a) (-b) (-(a + b)) (by omega)]
    simp only [shiftFunctorOpIso, eqToIso.hom, eqToIso.inv, eqToHom_refl, NatTrans.id_app,
      CategoryTheory.Functor.map_id, Category.id_comp]
    let T := totalObj S A.unop B
    let T' := totalObj S (A.unop⟦-a⟧) B
    erw [shiftAdd_transport_assoc T T' a b (- -a) (- -b) (- -(a + b))
      (Int.neg_neg a).symm (Int.neg_neg b).symm (Int.neg_neg (a + b)).symm
      (sh.left A.unop B (-a)).hom]
    simp only [Category.assoc]
    try rfl

end ShiftCoherence


section ProductShift

variable {C D : Type*} [Category* C] [Category* D]

private def shiftRightCore [HasShift D ℤ] : ShiftMkCore (C × D) ℤ where
  F a := (𝟭 C).prod (shiftFunctor D a)
  zero := NatIso.prod (Iso.refl (𝟭 C)) (shiftFunctorZero D ℤ)
  add a b := NatIso.prod (Iso.refl (𝟭 C)) (shiftFunctorAdd D a b)
  assoc_hom_app a b c K := by
    apply Prod.ext
    · simp [CategoryTheory.eqToHom_fst]
    · simpa [CategoryTheory.eqToHom_snd, shiftFunctorAdd'] using shiftFunctorAdd_assoc_hom_app a b c K.2
  zero_add_hom_app a K := by
    apply Prod.ext
    · simp [CategoryTheory.eqToHom_fst]
    · simpa [CategoryTheory.eqToHom_snd] using shiftFunctorAdd_zero_add_hom_app a K.2
  add_zero_hom_app a K := by
    apply Prod.ext
    · simp [CategoryTheory.eqToHom_fst]
    · simpa [CategoryTheory.eqToHom_snd] using shiftFunctorAdd_add_zero_hom_app a K.2

private abbrev HasShift.rightProduct [HasShift D ℤ] : HasShift (C × D) ℤ :=
  hasShiftMk _ _ (shiftRightCore (C := C) (D := D))

private def shiftLeftCore [HasShift C ℤ] : ShiftMkCore (C × D) ℤ where
  F a := (shiftFunctor C a).prod (𝟭 D)
  zero := NatIso.prod (shiftFunctorZero C ℤ) (Iso.refl (𝟭 D))
  add a b := NatIso.prod (shiftFunctorAdd C a b) (Iso.refl (𝟭 D))
  assoc_hom_app a b c K := by
    apply Prod.ext
    · simpa [CategoryTheory.eqToHom_fst, shiftFunctorAdd'] using shiftFunctorAdd_assoc_hom_app a b c K.1
    · simp [CategoryTheory.eqToHom_snd]
  zero_add_hom_app a K := by
    apply Prod.ext
    · simpa [CategoryTheory.eqToHom_fst] using shiftFunctorAdd_zero_add_hom_app a K.1
    · simp [CategoryTheory.eqToHom_snd]
  add_zero_hom_app a K := by
    apply Prod.ext
    · simpa [CategoryTheory.eqToHom_fst] using shiftFunctorAdd_add_zero_hom_app a K.1
    · simp [CategoryTheory.eqToHom_snd]

private abbrev HasShift.leftProduct [HasShift C ℤ] : HasShift (C × D) ℤ :=
  hasShiftMk _ _ (shiftLeftCore (C := C) (D := D))


variable {E F : Type*} [Category* E] [Category* F]

@[instance_reducible]
private def prodRightCommShift [HasShift D ℤ] [HasShift F ℤ]
    (L : C ⥤ E) (M : D ⥤ F) [M.CommShift ℤ] :
    letI : HasShift (C × D) ℤ := HasShift.rightProduct
    letI : HasShift (E × F) ℤ := HasShift.rightProduct
    (L.prod M).CommShift ℤ := by
  letI : HasShift (C × D) ℤ := HasShift.rightProduct
  letI : HasShift (E × F) ℤ := HasShift.rightProduct
  let e (a : ℤ) : shiftFunctor (C × D) a ⋙ L.prod M ≅ L.prod M ⋙ shiftFunctor (E × F) a :=
    NatIso.prod (Iso.refl L) (M.commShiftIso a)
  refine ⟨e, ?_, ?_⟩
  · apply Iso.ext_inv
    apply NatTrans.ext
    funext K
    rw [Functor.CommShift.isoZero_inv_app]
    apply Prod.ext
    · change 𝟙 _ = 𝟙 _ ≫ L.map (𝟙 _) 
      simp
    · have h := congrArg (fun t => t.inv.app K.2) (M.commShiftIso_zero ℤ)
      rw [Functor.CommShift.isoZero_inv_app] at h
      exact h
  · intro a b
    apply Iso.ext_inv
    apply NatTrans.ext
    funext K
    rw [Functor.CommShift.isoAdd_inv_app]
    apply Prod.ext
    · change 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ L.map (𝟙 _)
      simp
    · have h := congrArg (fun t => t.inv.app K.2) (M.commShiftIso_add a b)
      rw [Functor.CommShift.isoAdd_inv_app] at h
      exact h

@[instance_reducible]
private def prodLeftCommShift [HasShift C ℤ] [HasShift E ℤ]
    (L : C ⥤ E) (M : D ⥤ F) [L.CommShift ℤ] :
    letI : HasShift (C × D) ℤ := HasShift.leftProduct
    letI : HasShift (E × F) ℤ := HasShift.leftProduct
    (L.prod M).CommShift ℤ := by
  letI : HasShift (C × D) ℤ := HasShift.leftProduct
  letI : HasShift (E × F) ℤ := HasShift.leftProduct
  let e (a : ℤ) : shiftFunctor (C × D) a ⋙ L.prod M ≅ L.prod M ⋙ shiftFunctor (E × F) a :=
    NatIso.prod (L.commShiftIso a) (Iso.refl M)
  refine ⟨e, ?_, ?_⟩
  · apply Iso.ext_inv
    apply NatTrans.ext
    funext K
    rw [Functor.CommShift.isoZero_inv_app]
    apply Prod.ext
    · have h := congrArg (fun t => t.inv.app K.1) (L.commShiftIso_zero ℤ)
      rw [Functor.CommShift.isoZero_inv_app] at h
      exact h
    · change 𝟙 _ = 𝟙 _ ≫ M.map (𝟙 _)
      simp
  · intro a b
    apply Iso.ext_inv
    apply NatTrans.ext
    funext K
    rw [Functor.CommShift.isoAdd_inv_app]
    apply Prod.ext
    · have h := congrArg (fun t => t.inv.app K.1) (L.commShiftIso_add a b)
      rw [Functor.CommShift.isoAdd_inv_app] at h
      exact h
    · change 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ M.map (𝟙 _)
      simp

end ProductShift



section TotalShifts

@[instance_reducible]
private def totalRightCommShift {H : InternalMaps.{u}} {S : SignedModel H}
    (sh : ShiftComparisons S) (X : Scheme.{u}) :
    letI : HasShift ((Complex X)ᵒᵖ × Complex X) ℤ := HasShift.rightProduct
    (S.total X).CommShift ℤ := by
  letI : HasShift ((Complex X)ᵒᵖ × Complex X) ℤ := HasShift.rightProduct
  let e (a : ℤ) : S.total X ⋙ shiftFunctor (Complex X) a ≅
      shiftFunctor ((Complex X)ᵒᵖ × Complex X) a ⋙ S.total X :=
    NatIso.ofComponents (fun K => sh.right K.1.unop K.2 a)
      (fun f => rightShift_naturality sh f.1.unop f.2 a)
  refine ⟨fun a => (e a).symm, ?_, ?_⟩
  · apply Iso.ext_inv
    apply NatTrans.ext
    funext K
    rw [Functor.CommShift.isoZero_inv_app]
    exact rightShift_zero sh K.1.unop K.2
  · intro a b
    apply Iso.ext_inv
    apply NatTrans.ext
    funext K
    rw [Functor.CommShift.isoAdd_inv_app]
    exact rightShift_add sh K.1.unop K.2 a b

@[instance_reducible]
private def totalLeftCommShift {H : InternalMaps.{u}} {S : SignedModel H}
    (sh : ShiftComparisons S) (X : Scheme.{u}) :
    letI : HasShift ((Complex X)ᵒᵖ × Complex X) ℤ := HasShift.leftProduct
    (S.total X).CommShift ℤ := by
  letI : HasShift ((Complex X)ᵒᵖ × Complex X) ℤ := HasShift.leftProduct
  let e₀ (a : ℤ) : (S.total X) ⋙ shiftFunctor (Complex X) (- -a) ≅
      ((shiftFunctor (Complex X) (-a)).op.prod (𝟭 _)) ⋙ S.total X :=
    NatIso.ofComponents (fun K => sh.left K.1.unop K.2 (-a))
      (fun f => leftShift_naturality sh f.1.unop f.2 (-a))
  let e (a : ℤ) : shiftFunctor ((Complex X)ᵒᵖ × Complex X) a ⋙ S.total X ≅
      S.total X ⋙ shiftFunctor (Complex X) a :=
    (isoWhiskerLeft (S.total X)
      (eqToIso (congrArg (shiftFunctor (Complex X)) (Int.neg_neg a).symm)) ≪≫
      e₀ a ≪≫ isoWhiskerRight
        (NatIso.prod ((shiftFunctorOpIso (Complex X) a (-a) (by omega)).symm) (Iso.refl (𝟭 _)))
        (S.total X)).symm
  refine ⟨e, ?_, ?_⟩
  · apply Iso.ext_inv
    apply NatTrans.ext
    funext K
    rw [Functor.CommShift.isoZero_inv_app]
    letI := signedFirstCommShift sh K.2
    have h := congrArg (fun t => t.inv.app K.1) ((signedFirst S K.2).commShiftIso_zero ℤ)
    rw [Functor.CommShift.isoZero_inv_app] at h
    exact h
  · intro a b
    apply Iso.ext_inv
    apply NatTrans.ext
    funext K
    rw [Functor.CommShift.isoAdd_inv_app]
    letI := signedFirstCommShift sh K.2
    have h := congrArg (fun t => t.inv.app K.1) ((signedFirst S K.2).commShiftIso_add a b)
    rw [Functor.CommShift.isoAdd_inv_app] at h
    exact h

end TotalShifts

section InjectiveRepresentatives

instance injectivePlus_isStableUnderShift {X : Scheme.{u}} : (injectivePlus X).IsStableUnderShift ℤ where
  isStableUnderShiftBy a := ⟨fun I h => (injectiveShift (X := X) ⟨I, h⟩ a).property⟩

private theorem isKInjective_model (I : InjectiveComplex X) : I.obj.IsKInjective := by
  obtain ⟨n, hn⟩ := I.property.1
  haveI (r : ℤ) : Injective (I.obj.X r) := I.property.2 r
  exact CochainComplex.isKInjective_of_injective I.obj n

private theorem Q_map_surjective_to_model (A : Complex X) (I : InjectiveComplex X) :
    Function.Surjective (DerivedCategory.Q.map : (A ⟶ I.obj) → _) := by
  let Q := HomotopyCategory.quotient X.Modules (.up ℤ)
  let e := DerivedCategory.quotientCompQhIso X.Modules
  letI := isKInjective_model I
  intro g
  obtain ⟨g', hg'⟩ := (CochainComplex.IsKInjective.Qh_map_bijective (Q.obj A) I.obj).surjective
    ((e.hom.app A) ≫ g ≫ (e.inv.app I.obj))
  obtain ⟨f, hf⟩ := Q.map_surjective g'
  refine ⟨f, ?_⟩
  have h := e.hom.naturality f
  change DerivedCategory.Qh.map (Q.map f) ≫ e.hom.app I.obj =
    e.hom.app A ≫ DerivedCategory.Q.map f at h
  rw [hf, hg'] at h
  simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id] at h
  exact (cancel_epi (e.hom.app A)).mp h.symm

instance injectiveQ_full (X : Scheme.{u}) : (injectiveQ X).Full where
  map_surjective {I J} g := by
    let e := DerivedCategory.Plus.QCompιIso X.Modules
    let I' := (injectiveToPlus X).obj I
    let J' := (injectiveToPlus X).obj J
    obtain ⟨f, hf⟩ := Q_map_surjective_to_model I.obj J
      ((e.inv.app I') ≫ DerivedCategory.Plus.ι.map g ≫ (e.hom.app J'))
    refine ⟨(injectivePlus X).homMk f, DerivedCategory.Plus.ι.map_injective ?_⟩
    have h := e.hom.naturality ((injectiveToPlus X).map ((injectivePlus X).homMk f))
    change DerivedCategory.Plus.ι.map ((injectiveQ X).map ((injectivePlus X).homMk f)) ≫
        e.hom.app J' = e.hom.app I' ≫ DerivedCategory.Q.map f at h
    rw [hf, Iso.hom_inv_id_app_assoc] at h
    exact (cancel_mono (e.hom.app J')).mp h

/-- The cone of a map between injective models is again an injective model. -/
def injectiveModelCone {I J : InjectiveComplex X} (f : I ⟶ J) : InjectiveComplex X := by
  refine ⟨CochainComplex.mappingCone f.hom, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := I.property.1
    obtain ⟨j, hj⟩ := J.property.1
    refine ⟨min (i - 1) j, (CochainComplex.isStrictlyGE_iff _ _).mpr ?_⟩
    intro n hn
    exact (CochainComplex.mappingCone.isZero_X_iff f.hom n).mpr
      ⟨I.obj.isZero_of_isStrictlyGE i _ (by omega), J.obj.isZero_of_isStrictlyGE j _ (by omega)⟩
  · intro n
    letI := I.property.2 (n + 1)
    letI := J.property.2 n
    exact Injective.of_iso (HomologicalComplex.homotopyCofiber.XIsoBiprod f.hom n (n + 1) rfl).symm
      inferInstance

end InjectiveRepresentatives


section DerivedShifts

set_option allowUnsafeReducibility true in
attribute [local reducible] ObjectProperty.hasShift

open CategoryTheory.Localization (Lifting)

instance injectiveToPlus_commShift (X : Scheme.{u}) :
    (injectiveToPlus X).CommShift ℤ := by
  change ((CochainComplex.plus X.Modules).lift (injectivePlus X).ι (fun K => K.property.1)).CommShift ℤ
  infer_instance

instance injectiveQ_commShift (X : Scheme.{u}) :
    (injectiveQ X).CommShift ℤ :=
  inferInstanceAs ((injectiveToPlus X ⋙ DerivedCategory.Plus.Q).CommShift ℤ)

@[instance_reducible]
private def unboundedRightCommShift {H : InternalMaps.{u}} {S : SignedModel H}
    (sh : ShiftComparisons S) (X : Scheme.{u}) :
    letI : HasShift ((DC X)ᵒᵖ × DerivedCategory.Plus X.Modules) ℤ := HasShift.rightProduct
    (derivedHomUnbounded S X).CommShift ℤ := by
  letI : HasShift ((DC X)ᵒᵖ × DerivedCategory.Plus X.Modules) ℤ := HasShift.rightProduct
  letI : HasShift ((Complex X)ᵒᵖ × InjectiveComplex X) ℤ := HasShift.rightProduct
  letI : HasShift ((Complex X)ᵒᵖ × Complex X) ℤ := HasShift.rightProduct
  letI := totalRightCommShift sh X
  letI := prodRightCommShift (𝟭 (Complex X)ᵒᵖ) (injectivePlus X).ι
  letI := prodRightCommShift ((DerivedCategory.Q (C := X.Modules)).op) (injectiveQ X)
  letI : Lifting (homLocalization X) (sheafHomProperty X) (representativeHom S X)
      (derivedHomUnbounded S X) := ⟨derivedHomUnboundedFactors S X⟩
  exact Functor.commShiftOfLocalization (homLocalization X) (sheafHomProperty X) ℤ
    (representativeHom S X) (derivedHomUnbounded S X)

@[instance_reducible]
private def unboundedLeftCommShift {H : InternalMaps.{u}} {S : SignedModel H}
    (sh : ShiftComparisons S) (X : Scheme.{u}) :
    letI : HasShift ((DC X)ᵒᵖ × DerivedCategory.Plus X.Modules) ℤ := HasShift.leftProduct
    (derivedHomUnbounded S X).CommShift ℤ := by
  letI : HasShift ((DC X)ᵒᵖ × DerivedCategory.Plus X.Modules) ℤ := HasShift.leftProduct
  letI : HasShift ((Complex X)ᵒᵖ × InjectiveComplex X) ℤ := HasShift.leftProduct
  letI : HasShift ((Complex X)ᵒᵖ × Complex X) ℤ := HasShift.leftProduct
  letI := totalLeftCommShift sh X
  letI := prodLeftCommShift (𝟭 (Complex X)ᵒᵖ) (injectivePlus X).ι
  letI := prodLeftCommShift ((DerivedCategory.Q (C := X.Modules)).op) (injectiveQ X)
  letI : Lifting (homLocalization X) (sheafHomProperty X) (representativeHom S X)
      (derivedHomUnbounded S X) := ⟨derivedHomUnboundedFactors S X⟩
  exact Functor.commShiftOfLocalization (homLocalization X) (sheafHomProperty X) ℤ
    (representativeHom S X) (derivedHomUnbounded S X)


section PartialShift

variable {C D : Type*} [Category* C] [Category* D]

@[instance_reducible]
private def sectR_commShift [HasShift D ℤ] (K : C) :
    letI : HasShift (C × D) ℤ := HasShift.rightProduct
    (CategoryTheory.Prod.sectR K D).CommShift ℤ := by
  letI : HasShift (C × D) ℤ := HasShift.rightProduct
  refine ⟨fun _ => Iso.refl _, ?_, ?_⟩
  · apply Iso.ext
    apply NatTrans.ext
    funext L
    rw [Functor.CommShift.isoZero_hom_app]
    apply Prod.ext
    · change 𝟙 K = 𝟙 K ≫ 𝟙 K
      simp
    · exact (Iso.hom_inv_id_app (shiftFunctorZero D ℤ) L).symm
  · intro a b
    apply Iso.ext
    apply NatTrans.ext
    funext L
    rw [Functor.CommShift.isoAdd_hom_app]
    apply Prod.ext
    · change 𝟙 K = 𝟙 K ≫ 𝟙 K ≫ 𝟙 K ≫ 𝟙 K
      simp
    · change 𝟙 _ = (shiftFunctorAdd D a b).hom.app L ≫ 𝟙 _ ≫
        (shiftFunctor D b).map (𝟙 _) ≫ (shiftFunctorAdd D a b).inv.app L
      simp

@[instance_reducible]
private def sectL_commShift [HasShift C ℤ] (L : D) :
    letI : HasShift (C × D) ℤ := HasShift.leftProduct
    (CategoryTheory.Prod.sectL C L).CommShift ℤ := by
  letI : HasShift (C × D) ℤ := HasShift.leftProduct
  refine ⟨fun _ => Iso.refl _, ?_, ?_⟩
  · apply Iso.ext
    apply NatTrans.ext
    funext K
    rw [Functor.CommShift.isoZero_hom_app]
    apply Prod.ext
    · exact (Iso.hom_inv_id_app (shiftFunctorZero C ℤ) K).symm
    · change 𝟙 L = 𝟙 L ≫ 𝟙 L
      simp
  · intro a b
    apply Iso.ext
    apply NatTrans.ext
    funext K
    rw [Functor.CommShift.isoAdd_hom_app]
    apply Prod.ext
    · change 𝟙 _ = (shiftFunctorAdd C a b).hom.app K ≫ 𝟙 _ ≫
        (shiftFunctor C b).map (𝟙 _) ≫ (shiftFunctorAdd C a b).inv.app K
      simp
    · change 𝟙 L = 𝟙 L ≫ 𝟙 L ≫ 𝟙 L ≫ 𝟙 L
      simp

end PartialShift


@[instance_reducible]
def ambientFirstShift {H : InternalMaps.{u}} {S : SignedModel H}
    (sh : ShiftComparisons S) (M : DerivedCategory.Plus X.Modules) :
    (ambientFirst (derivedHomUnbounded S X) M).CommShift ℤ := by
  letI : HasShift ((DC X)ᵒᵖ × DerivedCategory.Plus X.Modules) ℤ := HasShift.leftProduct
  letI := unboundedLeftCommShift sh X
  letI := sectL_commShift (C := (DC X)ᵒᵖ) M
  infer_instance

@[instance_reducible]
def ambientSecondShift {H : InternalMaps.{u}} {S : SignedModel H}
    (sh : ShiftComparisons S) (G : DC X) :
    (ambientSecond (derivedHomUnbounded S X) G).CommShift ℤ := by
  letI : HasShift ((DC X)ᵒᵖ × DerivedCategory.Plus X.Modules) ℤ := HasShift.rightProduct
  letI := unboundedRightCommShift sh X
  letI := sectR_commShift (D := DerivedCategory.Plus X.Modules) (op G)
  infer_instance

@[instance_reducible]
def derivedSecondShift {H : InternalMaps.{u}} {S : SignedModel H}
    (sh : ShiftComparisons S) (G : DerivedCategory.Bounded X.Modules) :
    ((localizedModel S).second G).CommShift ℤ := by
  letI := ambientSecondShift sh (DerivedCategory.Bounded.ι.obj G)
  let e : (localizedModel S).second G ⋙ DerivedCategory.Plus.ι ≅
      ambientSecond (derivedHomUnbounded S X) (DerivedCategory.Bounded.ι.obj G) := Iso.refl _
  exact Functor.CommShift.ofComp e ℤ

@[instance_reducible]
def derivedFirstShift {H : InternalMaps.{u}} {S : SignedModel H}
    (sh : ShiftComparisons S) (M : DerivedCategory.Plus X.Modules) :
    ((localizedModel S).first M).CommShift ℤ := by
  letI := ambientFirstShift sh M
  let e : (localizedModel S).first M ⋙ DerivedCategory.Plus.ι ≅
      DerivedCategory.Bounded.ι.op ⋙ ambientFirst (derivedHomUnbounded S X) M := Iso.refl _
  exact Functor.CommShift.ofComp e ℤ

def modelShifts {H : InternalMaps.{u}} {S : SignedModel H} (sh : ShiftComparisons S) :
    ModelShifts S (derivedHomUnbounded S) (localizedModel S) where
  signedFirstShift := signedFirstCommShift sh
  signedSecondShift := signedSecondCommShift sh
  ambientFirstShift := ambientFirstShift sh
  ambientSecondShift := ambientSecondShift sh
  firstShift := derivedFirstShift sh
  secondShift := derivedSecondShift sh

private theorem ambientFirstShift_inv_app {H : InternalMaps.{u}} {S : SignedModel H}
    (sh : ShiftComparisons S) (M : DerivedCategory.Plus X.Modules) (G : (DC X)ᵒᵖ) (a : ℤ) :
    letI : HasShift ((DC X)ᵒᵖ × DerivedCategory.Plus X.Modules) ℤ := HasShift.leftProduct
    letI := unboundedLeftCommShift sh X
    letI := ambientFirstShift sh M
    ((ambientFirst (derivedHomUnbounded S X) M).commShiftIso a).inv.app G =
      ((derivedHomUnbounded S X).commShiftIso a).inv.app (G, M) := by
  dsimp [ambientFirstShift]
  rw [Functor.commShiftIso_comp_inv_app]
  change _ ≫ (derivedHomUnbounded S X).map (𝟙 _) = _
  erw [CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

private theorem ambientSecondShift_inv_app {H : InternalMaps.{u}} {S : SignedModel H}
    (sh : ShiftComparisons S) (G : DC X) (M : DerivedCategory.Plus X.Modules) (a : ℤ) :
    letI : HasShift ((DC X)ᵒᵖ × DerivedCategory.Plus X.Modules) ℤ := HasShift.rightProduct
    letI := unboundedRightCommShift sh X
    letI := ambientSecondShift sh G
    ((ambientSecond (derivedHomUnbounded S X) G).commShiftIso a).inv.app M =
      ((derivedHomUnbounded S X).commShiftIso a).inv.app (op G, M) := by
  dsimp [ambientSecondShift]
  rw [Functor.commShiftIso_comp_inv_app]
  change _ ≫ (derivedHomUnbounded S X).map (𝟙 _) = _
  erw [CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

theorem signedFirstComponent {H : InternalMaps.{u}} {S : SignedModel H}
    (sh : ShiftComparisons S) (A B : Complex X) (a : ℤ) :
    letI := signedFirstCommShift sh B
    ((signedFirst S B).commShiftIso (-a)).symm.app (op A) ≪≫
      (signedFirst S B).mapIso ((shiftFunctorOpIso _ (-a) a (by omega)).app (op A)) =
      sh.left A B a := by
  change (signedFirstShiftIso sh B (-a)).symm.app (op A) ≪≫
      (signedFirst S B).mapIso ((shiftFunctorOpIso _ (-a) a (by omega)).app (op A)) = _
  have aux (n m : ℤ) (h : n + m = 0) :
      (signedFirstShiftIso sh B n).symm.app (op A) ≪≫
        (signedFirst S B).mapIso ((shiftFunctorOpIso _ n m h).app (op A)) =
      eqToIso (congrArg (fun k : ℤ => (totalObj S A B)⟦k⟧) (show n = -m by omega)) ≪≫
        sh.left A B m := by
    obtain rfl : m = -n := by omega
    apply Iso.ext
    rw [Iso.trans_hom, Iso.trans_hom]
    change (signedFirstShiftIso sh B n).inv.app (op A) ≫
      (signedFirst S B).map ((shiftFunctorOpIso _ n (-n) (by omega)).hom.app (op A)) = _
    have hOp : (shiftFunctorOpIso (Complex X) n (-n) (by omega)).hom.app (op A) = 𝟙 _ := rfl
    rw [hOp]
    erw [CategoryTheory.Functor.map_id, Category.comp_id, signedFirstShiftIso_inv_app, eqToIso.hom]
  exact (aux (-a) a (by omega)).trans (Iso.refl_trans _)

theorem signedSecondComponent {H : InternalMaps.{u}} {S : SignedModel H}
    (sh : ShiftComparisons S) (A B : Complex X) (a : ℤ) :
    letI := signedSecondCommShift sh A
    ((signedSecond S A).commShiftIso a).symm.app B = sh.right A B a := rfl

private theorem localized_shift_inv_comp {C D E : Type*} [Category* C] [Category* D]
    [Category* E] [HasShift C ℤ] [HasShift D ℤ] [HasShift E ℤ]
    (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W] [L.CommShift ℤ]
    (R : C ⥤ E) [R.CommShift ℤ] (F : D ⥤ E) [Lifting L W R F]
    (a : ℤ) (K Y : C) (k : (L.obj K)⟦a⟧ ⟶ L.obj Y) (j : K⟦a⟧ ⟶ Y)
    (hj : (L.commShiftIso a).hom.app K ≫ k = L.map j) :
    letI := Functor.commShiftOfLocalization L W ℤ R F
    (F.commShiftIso a).inv.app (L.obj K) ≫ F.map k ≫ (Lifting.iso L W R F).hom.app Y =
      (shiftFunctor E a).map ((Lifting.iso L W R F).hom.app K) ≫
        (R.commShiftIso a).inv.app K ≫ R.map j := by
  rw [Functor.commShiftOfLocalization_iso_inv_app L W R F]
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc, hj]
  have hnat := (Lifting.iso L W R F).hom.naturality j
  change F.map (L.map j) ≫ (Lifting.iso L W R F).hom.app Y =
    (Lifting.iso L W R F).hom.app (K⟦a⟧) ≫ R.map j at hnat
  rw [hnat, Iso.inv_hom_id_app_assoc]

theorem injectiveQShiftIso_hom (I : InjectiveComplex X) (a : ℤ) :
    ((injectiveQ X).commShiftIso a).hom.app I = (injectiveQShiftIso I a).hom := by
  let P := DerivedCategory.Plus.ι (C := X.Modules)
  let Q := DerivedCategory.Plus.Q (C := X.Modules)
  let Q₀ : Complex X ⥤ DC X := DerivedCategory.Q
  let Cι := CochainComplex.Plus.ι X.Modules
  let J := (injectiveToPlus X).obj I
  let M := Q.obj J
  let e := DerivedCategory.Plus.QCompιIso X.Modules
  apply P.map_injective
  have hI : ((injectiveToPlus X).commShiftIso a).hom.app I = 𝟙 (J⟦a⟧) := by
    let eI : injectiveToPlus X ⋙ Cι ≅ (injectivePlus X).ι := Iso.refl _
    apply Cι.map_injective
    change Cι.map ((Functor.CommShift.OfComp.iso eI a).hom.app I) = _
    rw [Functor.CommShift.OfComp.map_iso_hom_app]
    have h₁ : (((injectivePlus X).ι).commShiftIso a).hom.app I = 𝟙 _ := by
      with_unfolding_all rfl
    have h₂ : (Cι.commShiftIso a).inv.app J = 𝟙 _ := by
      with_unfolding_all rfl
    rw [h₁, h₂]
    let K := (I.obj⟦a⟧)
    change 𝟙 K ≫ 𝟙 K ≫ (shiftFunctor (Complex X) a).map (𝟙 I.obj) ≫ 𝟙 K = Cι.map (𝟙 (J⟦a⟧))
    rw [Cι.map_id, (shiftFunctor (Complex X) a).map_id]
    exact (Category.id_comp _).trans ((Category.id_comp _).trans (Category.id_comp _))
  change P.map (((injectiveToPlus X ⋙ Q).commShiftIso a).hom.app I) =
    P.map (P.preimageIso
      (e.app (J⟦a⟧) ≪≫ (Q₀.commShiftIso a).app I.obj ≪≫
        (shiftFunctor (DC X) a).mapIso (e.app J).symm ≪≫ (P.commShiftIso a).symm.app M)).hom
  rw [Functor.commShiftIso_comp_hom_app, hI]
  erw [Q.map_id, Category.id_comp]
  rw [Functor.preimageIso_hom, P.map_preimage]
  change P.map ((Functor.CommShift.OfComp.iso e a).hom.app J) = _
  rw [Functor.CommShift.OfComp.map_iso_hom_app, Functor.commShiftIso_comp_hom_app]
  have hJ : (Cι.commShiftIso a).hom.app J = 𝟙 (I.obj⟦a⟧) := by
    with_unfolding_all rfl
  rw [hJ]
  erw [Q₀.map_id, Category.id_comp]
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv,
    Functor.mapIso_hom, Category.assoc]
  rfl

theorem ambientSecondOnRepresentatives {H : InternalMaps.{u}} {S : SignedModel H}
    (sh : ShiftComparisons S) (A : Complex X) (I : InjectiveComplex X) (a : ℤ) :
    let M := (injectiveQ X).obj I
    let P := ambientSecond (derivedHomUnbounded S X) (DerivedCategory.Q.obj A)
    letI := ambientSecondShift sh (DerivedCategory.Q.obj A)
    (P.commShiftIso a).symm.app M ≪≫ P.mapIso (injectiveQShiftIso I a).symm ≪≫
      (derivedHomUnboundedFactors S X).app (op A, injectiveShift I a) =
    (shiftFunctor (DC X) a).mapIso ((derivedHomUnboundedFactors S X).app (op A, I)) ≪≫
      ((DerivedCategory.Q.commShiftIso a).app (totalObj S A I.obj)).symm ≪≫
      DerivedCategory.Q.mapIso (sh.right A I.obj a) := by
  let Q : Complex X ⥤ DC X := DerivedCategory.Q
  let L := homLocalization X
  let W := sheafHomProperty X
  let F := derivedHomUnbounded S X
  let e := derivedHomUnboundedFactors S X
  let R := representativeHom S X
  let J := injectiveShift I a
  let M := (injectiveQ X).obj I
  let G := op (Q.obj A)
  letI : HasShift ((DC X)ᵒᵖ × DerivedCategory.Plus X.Modules) ℤ := HasShift.rightProduct
  letI : HasShift ((Complex X)ᵒᵖ × InjectiveComplex X) ℤ := HasShift.rightProduct
  letI : HasShift ((Complex X)ᵒᵖ × Complex X) ℤ := HasShift.rightProduct
  letI := totalRightCommShift sh X
  letI := prodRightCommShift (𝟭 (Complex X)ᵒᵖ) (injectivePlus X).ι
  letI := prodRightCommShift Q.op (injectiveQ X)
  letI : Lifting L W R F := ⟨e⟩
  letI := ambientSecondShift sh (Q.obj A)
  let k : (G, M⟦a⟧) ⟶ L.obj (op A, J) :=
    Prod.mkHom (𝟙 G) (injectiveQShiftIso I a).inv
  let j : (op A, J) ⟶ (op A, J) := 𝟙 _
  have hj : (L.commShiftIso a).hom.app (op A, I) ≫ k = L.map j := by
    rw [show j = 𝟙 _ from rfl, CategoryTheory.Functor.map_id]
    apply Prod.ext
    · change 𝟙 G ≫ 𝟙 G = 𝟙 G
      exact Category.id_comp _
    · change ((injectiveQ X).commShiftIso a).hom.app I ≫ (injectiveQShiftIso I a).inv = 𝟙 _
      rw [injectiveQShiftIso_hom, Iso.hom_inv_id]
  have h := localized_shift_inv_comp L W R F a (op A, I) (op A, J) k j hj
  apply Iso.ext
  change ((ambientSecond F (Q.obj A)).commShiftIso a).inv.app M ≫ F.map k ≫
    e.hom.app (op A, J) = (shiftFunctor (DC X) a).map (e.hom.app (op A, I)) ≫
      (Q.commShiftIso a).inv.app (totalObj S A I.obj) ≫ Q.map (sh.right A I.obj a).hom
  rw [ambientSecondShift_inv_app]
  refine h.trans ?_
  rw [show j = 𝟙 _ from rfl]
  erw [R.map_id, Category.comp_id]
  have hι : (((injectivePlus X).ι).commShiftIso a).inv.app I = 𝟙 _ := by
    with_unfolding_all rfl
  have hP : (((𝟭 (Complex X)ᵒᵖ).prod (injectivePlus X).ι).commShiftIso a).inv.app (op A, I) =
      𝟙 (op A, J.obj) := by
    apply Prod.ext
    · rfl
    · exact hι
  congr 1
  change ((R.commShiftIso a).inv.app (op A, I)) = _
  dsimp only [R, representativeHom]
  rw [Functor.commShiftIso_comp_inv_app, hP]
  erw [CategoryTheory.Functor.map_id, Category.comp_id, Functor.commShiftIso_comp_inv_app]
  rfl

theorem ambientFirstOnRepresentatives {H : InternalMaps.{u}} {S : SignedModel H}
    (sh : ShiftComparisons S) (A : Complex X) (I : InjectiveComplex X) (a : ℤ) :
    let G := DerivedCategory.Q.obj A
    let M := (injectiveQ X).obj I
    let P := ambientFirst (derivedHomUnbounded S X) M
    letI := ambientFirstShift sh M
    let eOp := (shiftFunctorOpIso _ (-a) a (by omega)).app (op G)
    (P.commShiftIso (-a)).symm.app (op G) ≪≫
      P.mapIso (eOp ≪≫ Iso.op ((DerivedCategory.Q.commShiftIso a).app A)) ≪≫
      (derivedHomUnboundedFactors S X).app (op (A⟦a⟧), I) =
    (shiftFunctor (DC X) (-a)).mapIso ((derivedHomUnboundedFactors S X).app (op A, I)) ≪≫
      ((DerivedCategory.Q.commShiftIso (-a)).app (totalObj S A I.obj)).symm ≪≫
      DerivedCategory.Q.mapIso (sh.left A I.obj a) := by
  let Q : Complex X ⥤ DC X := DerivedCategory.Q
  let L := homLocalization X
  let W := sheafHomProperty X
  let F := derivedHomUnbounded S X
  let e := derivedHomUnboundedFactors S X
  let R := representativeHom S X
  let M := (injectiveQ X).obj I
  let G := op (Q.obj A)
  letI : HasShift ((DC X)ᵒᵖ × DerivedCategory.Plus X.Modules) ℤ := HasShift.leftProduct
  letI : HasShift ((Complex X)ᵒᵖ × InjectiveComplex X) ℤ := HasShift.leftProduct
  letI : HasShift ((Complex X)ᵒᵖ × Complex X) ℤ := HasShift.leftProduct
  letI := totalLeftCommShift sh X
  letI := prodLeftCommShift (𝟭 (Complex X)ᵒᵖ) (injectivePlus X).ι
  letI := prodLeftCommShift Q.op (injectiveQ X)
  letI : Lifting L W R F := ⟨e⟩
  letI := ambientFirstShift sh M
  let eOp := (shiftFunctorOpIso (DC X) (-a) a (by omega)).app G
  let eC := (shiftFunctorOpIso (Complex X) (-a) a (by omega)).app (op A)
  let k : (G⟦-a⟧, M) ⟶ L.obj (op (A⟦a⟧), I) :=
    Prod.mkHom (eOp.hom ≫ ((Q.commShiftIso a).hom.app A).op) (𝟙 M)
  let j : ((op A)⟦-a⟧, I) ⟶ (op (A⟦a⟧), I) := Prod.mkHom eC.hom (𝟙 I)
  have hj : (L.commShiftIso (-a)).hom.app (op A, I) ≫ k = L.map j := by
    apply Prod.ext
    · change (Q.op.commShiftIso (-a)).hom.app (op A) ≫
        (eOp.hom ≫ ((Q.commShiftIso a).hom.app A).op) = Q.op.map eC.hom
      rw [Functor.op_commShiftIso_hom_app Q (op A) (-a) a (by omega)]
      simp only [Category.assoc]
      change Q.op.map eC.hom ≫ ((Q.commShiftIso a).inv.app A).op ≫ eOp.inv ≫
          eOp.hom ≫ ((Q.commShiftIso a).hom.app A).op = _
      rw [Iso.inv_hom_id_assoc, ← op_comp, Iso.hom_inv_id_app, op_id]
      exact Category.comp_id _
    · change 𝟙 M ≫ 𝟙 M = (injectiveQ X).map (𝟙 I)
      rw [Category.id_comp, CategoryTheory.Functor.map_id]
  have h := localized_shift_inv_comp L W R F (-a) (op A, I) (op (A⟦a⟧), I) k j hj
  apply Iso.ext
  change ((ambientFirst F M).commShiftIso (-a)).inv.app G ≫ F.map k ≫
    e.hom.app (op (A⟦a⟧), I) = (shiftFunctor (DC X) (-a)).map (e.hom.app (op A, I)) ≫
      (Q.commShiftIso (-a)).inv.app (totalObj S A I.obj) ≫ Q.map (sh.left A I.obj a).hom
  rw [ambientFirstShift_inv_app]
  refine h.trans ?_
  have hP : (((𝟭 (Complex X)ᵒᵖ).prod (injectivePlus X).ι).commShiftIso (-a)).inv.app (op A, I) =
      𝟙 ((op A)⟦-a⟧, I.obj) := by
    apply Prod.ext <;> rfl
  congr 1
  dsimp only [R, representativeHom]
  rw [Functor.commShiftIso_comp_inv_app, hP]
  erw [CategoryTheory.Functor.map_id, Category.comp_id, Functor.commShiftIso_comp_inv_app]
  simp only [Category.assoc]
  change (Q.commShiftIso (-a)).inv.app (totalObj S A I.obj) ≫
    Q.map ((signedFirstShiftIso sh I.obj (-a)).inv.app (op A)) ≫
    Q.map ((signedFirst S I.obj).map eC.hom) = _
  rw [← Q.map_comp]
  exact congrArg (fun f => (Q.commShiftIso (-a)).inv.app (totalObj S A I.obj) ≫ Q.map f)
    (congrArg Iso.hom (signedFirstComponent sh A I.obj a))

private theorem ambientFirstShift_hom_app {H : InternalMaps.{u}} {S : SignedModel H}
    (sh : ShiftComparisons S) (M : DerivedCategory.Plus X.Modules) (G : (DC X)ᵒᵖ) (a : ℤ) :
    letI : HasShift ((DC X)ᵒᵖ × DerivedCategory.Plus X.Modules) ℤ := HasShift.leftProduct
    letI := unboundedLeftCommShift sh X
    letI := ambientFirstShift sh M
    ((ambientFirst (derivedHomUnbounded S X) M).commShiftIso a).hom.app G =
      ((derivedHomUnbounded S X).commShiftIso a).hom.app (G, M) := by
  dsimp [ambientFirstShift]
  rw [Functor.commShiftIso_comp_hom_app]
  change (derivedHomUnbounded S X).map (𝟙 _) ≫ _ = _
  erw [CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

private theorem ambientSecondShift_hom_app {H : InternalMaps.{u}} {S : SignedModel H}
    (sh : ShiftComparisons S) (G : DC X) (M : DerivedCategory.Plus X.Modules) (a : ℤ) :
    letI : HasShift ((DC X)ᵒᵖ × DerivedCategory.Plus X.Modules) ℤ := HasShift.rightProduct
    letI := unboundedRightCommShift sh X
    letI := ambientSecondShift sh G
    ((ambientSecond (derivedHomUnbounded S X) G).commShiftIso a).hom.app M =
      ((derivedHomUnbounded S X).commShiftIso a).hom.app (op G, M) := by
  dsimp [ambientSecondShift]
  rw [Functor.commShiftIso_comp_hom_app]
  change (derivedHomUnbounded S X).map (𝟙 _) ≫ _ = _
  erw [CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

theorem ambientFirstFixedInput {H : InternalMaps.{u}} {S : SignedModel H}
    (sh : ShiftComparisons S) {M N : DerivedCategory.Plus X.Modules} (i : M ≅ N) :
    letI := ambientFirstShift sh M
    letI := ambientFirstShift sh N
    NatTrans.CommShift (ambientFirstIso (derivedHomUnbounded S X) i).hom ℤ := by
  letI := ambientFirstShift sh M
  letI := ambientFirstShift sh N
  letI : HasShift ((DC X)ᵒᵖ × DerivedCategory.Plus X.Modules) ℤ := HasShift.leftProduct
  letI := unboundedLeftCommShift sh X
  let F := derivedHomUnbounded S X
  constructor
  intro a
  apply NatTrans.ext
  funext G
  let k : (G, M) ⟶ (G, N) := Prod.mkHom (𝟙 G) i.hom
  let k' : (G⟦a⟧, M) ⟶ (G⟦a⟧, N) := Prod.mkHom (𝟙 (G⟦a⟧)) i.hom
  change ((ambientFirst F M).commShiftIso a).hom.app G ≫ (F.map k)⟦a⟧' =
    F.map k' ≫ ((ambientFirst F N).commShiftIso a).hom.app G
  rw [ambientFirstShift_hom_app, ambientFirstShift_hom_app]
  have hk : (shiftFunctor ((DC X)ᵒᵖ × DerivedCategory.Plus X.Modules) a).map k = k' := by
    apply Prod.ext
    · change (shiftFunctor _ a).map (𝟙 G) = _
      exact (shiftFunctor _ a).map_id _
    · rfl
  have h := ((F.commShiftIso a).hom.naturality k).symm
  change _ = F.map ((shiftFunctor _ a).map k) ≫ _ at h
  rw [hk] at h
  exact h

theorem ambientSecondFixedInput {H : InternalMaps.{u}} {S : SignedModel H}
    (sh : ShiftComparisons S) {G K : DC X} (i : G ≅ K) :
    letI := ambientSecondShift sh G
    letI := ambientSecondShift sh K
    NatTrans.CommShift (ambientSecondIso (derivedHomUnbounded S X) i).hom ℤ := by
  letI := ambientSecondShift sh G
  letI := ambientSecondShift sh K
  letI : HasShift ((DC X)ᵒᵖ × DerivedCategory.Plus X.Modules) ℤ := HasShift.rightProduct
  letI := unboundedRightCommShift sh X
  let F := derivedHomUnbounded S X
  constructor
  intro a
  apply NatTrans.ext
  funext M
  let k : (op K, M) ⟶ (op G, M) := Prod.mkHom i.hom.op (𝟙 M)
  let k' : (op K, M⟦a⟧) ⟶ (op G, M⟦a⟧) := Prod.mkHom i.hom.op (𝟙 (M⟦a⟧))
  change ((ambientSecond F K).commShiftIso a).hom.app M ≫ (F.map k)⟦a⟧' =
    F.map k' ≫ ((ambientSecond F G).commShiftIso a).hom.app M
  rw [ambientSecondShift_hom_app, ambientSecondShift_hom_app]
  have hk : (shiftFunctor ((DC X)ᵒᵖ × DerivedCategory.Plus X.Modules) a).map k = k' := by
    apply Prod.ext
    · rfl
    · change (shiftFunctor _ a).map (𝟙 M) = _
      exact (shiftFunctor _ a).map_id _
  have h := ((F.commShiftIso a).hom.naturality k).symm
  change _ = F.map ((shiftFunctor _ a).map k) ≫ _ at h
  rw [hk] at h
  exact h

theorem firstOnRepresentatives {H : InternalMaps.{u}} {S : SignedModel H}
    (sh : ShiftComparisons S) (A : BoundedComplex X) (I : InjectiveComplex X)
      (a : ℤ) :
    let G := (boundedQ X).obj A
    let M := (injectiveQ X).obj I
    letI := derivedFirstShift sh M
    let F := (localizedModel S).first M
    let eA : (boundedQ X).obj (boundedShift A a) ≅ G⟦a⟧ :=
      DerivedCategory.Bounded.ι.preimageIso
        ((DerivedCategory.Q.commShiftIso a).app A.obj ≪≫
          ((DerivedCategory.Bounded.ι.commShiftIso a).app G).symm)
    let eOp := (Pretriangulated.shiftFunctorOpIso _ (-a) a (by omega)).app (op G)
    DerivedCategory.Plus.ι.mapIso
      ((F.commShiftIso (-a)).symm.app (op G) ≪≫ F.mapIso (eOp ≪≫ Iso.op eA)) ≪≫
      (localizedModel S).realize (boundedShift A a) I =
    (DerivedCategory.Plus.ι.commShiftIso (-a)).app (F.obj (op G)) ≪≫
      (shiftFunctor (DC X) (-a)).mapIso ((localizedModel S).realize A I) ≪≫
      ((DerivedCategory.Q.commShiftIso (-a)).app (totalObj S A.obj I.obj)).symm ≪≫
      DerivedCategory.Q.mapIso (sh.left A.obj I.obj a) := by
  let Q : Complex X ⥤ DC X := DerivedCategory.Q
  let P := DerivedCategory.Plus.ι (C := X.Modules)
  let T := DerivedCategory.Bounded.ι (C := X.Modules)
  let G := (boundedQ X).obj A
  let M := (injectiveQ X).obj I
  let F := (localizedModel S).first M
  let B := ambientFirst (derivedHomUnbounded S X) M
  letI := ambientFirstShift sh M
  letI := derivedFirstShift sh M
  let e : F ⋙ P ≅ T.op ⋙ B := Iso.refl _
  let eA : (boundedQ X).obj (boundedShift A a) ≅ G⟦a⟧ :=
    T.preimageIso ((Q.commShiftIso a).app A.obj ≪≫ ((T.commShiftIso a).app G).symm)
  let eOp := (shiftFunctorOpIso _ (-a) a (by omega)).app (op G)
  let eOp' := (shiftFunctorOpIso _ (-a) a (by omega)).app (op (Q.obj A.obj))
  have he : P.map ((F.commShiftIso (-a)).inv.app (op G)) =
      (P.commShiftIso (-a)).hom.app (F.obj (op G)) ≫
        (B.commShiftIso (-a)).inv.app (op (Q.obj A.obj)) ≫
        B.map ((T.op.commShiftIso (-a)).inv.app (op G)) := by
    change P.map ((Functor.CommShift.OfComp.iso e (-a)).inv.app (op G)) = _
    rw [Functor.CommShift.OfComp.map_iso_inv_app]
    change _ ≫ (shiftFunctor (DC X) (-a)).map (𝟙 _) ≫ _ ≫ 𝟙 _ = _
    erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
    rw [Functor.commShiftIso_comp_inv_app]
    rfl
  have hk : (T.op.commShiftIso (-a)).inv.app (op G) ≫ T.op.map (eOp.hom ≫ eA.hom.op) =
      eOp'.hom ≫ ((Q.commShiftIso a).hom.app A.obj).op := by
    rw [Functor.op_commShiftIso_inv_app T (op G) (-a) a (by omega), Functor.map_comp]
    simp only [Category.assoc]
    change eOp'.hom ≫ ((T.commShiftIso a).hom.app G).op ≫ T.op.map eOp.inv ≫
        T.op.map eOp.hom ≫ (T.map eA.hom).op = _
    rw [← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp, ← op_comp]
    have heA : T.map eA.hom = (Q.commShiftIso a).hom.app A.obj ≫ (T.commShiftIso a).inv.app G :=
      T.map_preimage _
    rw [heA, Category.assoc, Iso.inv_hom_id_app]
    erw [Category.comp_id]
  have h := congrArg Iso.hom (ambientFirstOnRepresentatives sh A.obj I a)
  apply Iso.ext
  change P.map ((F.commShiftIso (-a)).inv.app (op G) ≫ F.map (eOp.hom ≫ eA.hom.op)) ≫
      ((localizedModel S).realize (boundedShift A a) I).hom =
    (P.commShiftIso (-a)).hom.app (F.obj (op G)) ≫
      (shiftFunctor (DC X) (-a)).map (((localizedModel S).realize A I).hom) ≫
      (Q.commShiftIso (-a)).inv.app (totalObj S A.obj I.obj) ≫ Q.map (sh.left A.obj I.obj a).hom
  rw [Functor.map_comp, he, realize_hom, realize_hom]
  simp only [Category.assoc]
  change _ ≫ _ ≫ B.map ((T.op.commShiftIso (-a)).inv.app (op G)) ≫
    B.map (T.op.map (eOp.hom ≫ eA.hom.op)) ≫ _ = _
  rw [← Functor.map_comp_assoc, hk]
  change (B.commShiftIso (-a)).inv.app (op (Q.obj A.obj)) ≫
    B.map (eOp'.hom ≫ ((Q.commShiftIso a).hom.app A.obj).op) ≫
    (derivedHomUnboundedFactors S X).hom.app (op (A.obj⟦a⟧), I) =
      (shiftFunctor (DC X) (-a)).map ((derivedHomUnboundedFactors S X).hom.app (op A.obj, I)) ≫
      (Q.commShiftIso (-a)).inv.app (totalObj S A.obj I.obj) ≫ Q.map (sh.left A.obj I.obj a).hom at h
  exact congrArg (fun p => (P.commShiftIso (-a)).hom.app (F.obj (op G)) ≫ p) h

theorem secondOnRepresentatives {H : InternalMaps.{u}} {S : SignedModel H}
    (sh : ShiftComparisons S) (A : BoundedComplex X) (I : InjectiveComplex X)
      (a : ℤ) :
    let G := (boundedQ X).obj A
    let M := (injectiveQ X).obj I
    letI := derivedSecondShift sh G
    let F := (localizedModel S).second G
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
      (localizedModel S).realize A (injectiveShift I a) =
    (DerivedCategory.Plus.ι.commShiftIso a).app (F.obj M) ≪≫
      (shiftFunctor (DC X) a).mapIso ((localizedModel S).realize A I) ≪≫
      ((DerivedCategory.Q.commShiftIso a).app (totalObj S A.obj I.obj)).symm ≪≫
      DerivedCategory.Q.mapIso (sh.right A.obj I.obj a) := by
  let Q : Complex X ⥤ DC X := DerivedCategory.Q
  let P := DerivedCategory.Plus.ι (C := X.Modules)
  let G := (boundedQ X).obj A
  let M := (injectiveQ X).obj I
  let F := (localizedModel S).second G
  let B := ambientSecond (derivedHomUnbounded S X) (Q.obj A.obj)
  letI := ambientSecondShift sh (Q.obj A.obj)
  letI := derivedSecondShift sh G
  let e : F ⋙ P ≅ B := Iso.refl _
  let eI := injectiveQShiftIso I a
  have he : P.map ((F.commShiftIso a).inv.app M) =
      (P.commShiftIso a).hom.app (F.obj M) ≫ (B.commShiftIso a).inv.app M := by
    change P.map ((Functor.CommShift.OfComp.iso e a).inv.app M) = _
    rw [Functor.CommShift.OfComp.map_iso_inv_app]
    change _ ≫ (shiftFunctor (DC X) a).map (𝟙 _) ≫ _ ≫ 𝟙 _ = _
    erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  have h := congrArg Iso.hom (ambientSecondOnRepresentatives sh A.obj I a)
  apply Iso.ext
  change P.map ((F.commShiftIso a).inv.app M ≫ F.map eI.inv) ≫
      ((localizedModel S).realize A (injectiveShift I a)).hom =
    (P.commShiftIso a).hom.app (F.obj M) ≫
      (shiftFunctor (DC X) a).map (((localizedModel S).realize A I).hom) ≫
      (Q.commShiftIso a).inv.app (totalObj S A.obj I.obj) ≫ Q.map (sh.right A.obj I.obj a).hom
  rw [Functor.map_comp, he, realize_hom, realize_hom]
  simp only [Category.assoc]
  change (P.commShiftIso a).hom.app (F.obj M) ≫ (B.commShiftIso a).inv.app M ≫
    B.map eI.inv ≫ _ = _
  change (B.commShiftIso a).inv.app M ≫ B.map eI.inv ≫
    (derivedHomUnboundedFactors S X).hom.app (op A.obj, injectiveShift I a) =
      (shiftFunctor (DC X) a).map ((derivedHomUnboundedFactors S X).hom.app (op A.obj, I)) ≫
      (Q.commShiftIso a).inv.app (totalObj S A.obj I.obj) ≫ Q.map (sh.right A.obj I.obj a).hom at h
  exact congrArg (fun p => (P.commShiftIso a).hom.app (F.obj M) ≫ p) h


theorem modelShiftLaws {H : InternalMaps.{u}} {S : SignedModel H}
    (sh : ShiftComparisons S) :
    ModelShiftLaws sh (derivedHomUnboundedFactors S) (modelShifts sh) where
  signedFirstComponent := signedFirstComponent sh
  signedSecondComponent := signedSecondComponent sh
  ambientFirstOnRepresentatives := ambientFirstOnRepresentatives sh
  ambientSecondOnRepresentatives := ambientSecondOnRepresentatives sh
  ambientFirstFixedInput := ambientFirstFixedInput sh
  ambientSecondFixedInput := ambientSecondFixedInput sh
  firstOnRepresentatives := firstOnRepresentatives sh
  secondOnRepresentatives := secondOnRepresentatives sh

def modelConstruction {H : InternalMaps.{u}} {S : SignedModel H}
    (sh : ShiftComparisons S) (ev : Specs.SchemeFoundations.DerivedSheafHomCochains.UnitComparison S) :
    ModelConstruction sh ev where
  ambient := derivedHomUnbounded S
  factors := derivedHomUnboundedFactors S
  localized := localizedModel S
  boundedAmbient _ := Iso.refl _
  realize_ambient A I := by
    apply Iso.ext
    rw [realize_hom]
    exact (Category.id_comp _).symm
  openComparison := derivedOpenComparison S
  unitComparison := derivedUnitComparison ev
  shifts := modelShifts sh
  shiftLaws := modelShiftLaws sh

theorem models : modelsType.{u} :=
  fun _ sh ev => ⟨modelConstruction sh ev⟩

/-- The first bounded partial functor is the ambient partial functor on the bounded source. -/
def derivedFirstAmbientIso {H : InternalMaps.{u}} (S : SignedModel H)
    (M : DerivedCategory.Plus X.Modules) :
    (localizedModel S).first M ⋙ DerivedCategory.Plus.ι ≅
      DerivedCategory.Bounded.ι.op ⋙ ambientFirst (derivedHomUnbounded S X) M :=
  Iso.refl _

theorem derivedFirstAmbientCommShift {H : InternalMaps.{u}} {S : SignedModel H}
    (sh : ShiftComparisons S) (M : DerivedCategory.Plus X.Modules) :
    letI := derivedFirstShift sh M
    letI := ambientFirstShift sh M
    NatTrans.CommShift (derivedFirstAmbientIso S M).hom ℤ :=
  letI := ambientFirstShift sh M
  Functor.CommShift.ofComp_compatibility (derivedFirstAmbientIso S M) ℤ

/-- At a bounded fixed source the second partial functor is the ambient functor into the
bounded-below category. -/
def derivedSecondAmbientIso {H : InternalMaps.{u}} (S : SignedModel H)
    (G : DerivedCategory.Bounded X.Modules) :
    (localizedModel S).second G ⋙ DerivedCategory.Plus.ι ≅
      ambientSecond (derivedHomUnbounded S X) (DerivedCategory.Bounded.ι.obj G) :=
  Iso.refl _

theorem derivedSecondAmbientCommShift {H : InternalMaps.{u}} {S : SignedModel H}
    (sh : ShiftComparisons S) (G : DerivedCategory.Bounded X.Modules) :
    letI := derivedSecondShift sh G
    letI := ambientSecondShift sh (DerivedCategory.Bounded.ι.obj G)
    NatTrans.CommShift (derivedSecondAmbientIso S G).hom ℤ :=
  letI := ambientSecondShift sh (DerivedCategory.Bounded.ι.obj G)
  Functor.CommShift.ofComp_compatibility (derivedSecondAmbientIso S G) ℤ

end DerivedShifts


theorem injectiveModelCone_laws : injectiveConeExists.{u} :=
  ⟨@injectiveModelCone, fun _ => rfl⟩

/-- The localized comparison with all source cochains and a fixed injective coefficient. -/
def ambientFirstRepresentativeIso {H : InternalMaps.{u}} (S : SignedModel H)
    (I : InjectiveComplex X) :
    DerivedCategory.Q.op ⋙ ambientFirst (derivedHomUnbounded S X) ((injectiveQ X).obj I) ≅
      signedFirst S I.obj ⋙ DerivedCategory.Q :=
  NatIso.ofComponents (fun A => (derivedHomUnboundedFactors S X).app (A, I))
    (by
      intro A B f
      let Q : Complex X ⥤ DC X := DerivedCategory.Q
      let F := derivedHomUnbounded S X
      let γ := derivedHomUnboundedFactors S X
      have h := γ.hom.naturality (Prod.mkHom f (𝟙 I))
      change F.map (Prod.mkHom (Q.op.map f) ((injectiveQ X).map (𝟙 I))) ≫ γ.hom.app (B, I) =
        γ.hom.app (A, I) ≫ Q.map ((S.total X).map
          (Prod.mkHom f ((injectivePlus X).ι.map (𝟙 I)))) at h
      rw [(injectiveQ X).map_id, ((injectivePlus X).ι).map_id] at h
      exact h)

/-- The localized comparison with a fixed source cochain and all injective coefficients. -/
def ambientSecondRepresentativeIso {H : InternalMaps.{u}} (S : SignedModel H)
    (A : Complex X) :
    injectiveQ X ⋙ ambientSecond (derivedHomUnbounded S X) (DerivedCategory.Q.obj A) ≅
      (injectivePlus X).ι ⋙ signedSecond S A ⋙ DerivedCategory.Q :=
  NatIso.ofComponents (fun I => (derivedHomUnboundedFactors S X).app (op A, I))
    (by
      intro I J f
      let Q : Complex X ⥤ DC X := DerivedCategory.Q
      let F := derivedHomUnbounded S X
      let γ := derivedHomUnboundedFactors S X
      have h := γ.hom.naturality (Prod.mkHom (𝟙 (op A)) f)
      change F.map (Prod.mkHom (Q.op.map (𝟙 (op A))) ((injectiveQ X).map f)) ≫ γ.hom.app (op A, J) =
        γ.hom.app (op A, I) ≫ Q.map ((S.total X).map (Prod.mkHom (𝟙 (op A)) f.hom)) at h
      rw [Q.op.map_id] at h
      exact h)

section RepresentativeShifts

open CategoryTheory.Localization (Lifting)


/-- The model isomorphism preserves the opposite source shift on every cochain. -/
theorem ambientFirstRepresentativeCommShift {H : InternalMaps.{u}} {S : SignedModel H}
    (sh : ShiftComparisons S) (I : InjectiveComplex X) :
    letI := ambientFirstShift sh ((injectiveQ X).obj I)
    letI := signedFirstCommShift sh I.obj
    NatTrans.CommShift (ambientFirstRepresentativeIso S I).hom ℤ := by
  let Q : Complex X ⥤ DC X := DerivedCategory.Q
  let L := homLocalization X
  let W := sheafHomProperty X
  let F := derivedHomUnbounded S X
  let R := representativeHom S X
  let γ := derivedHomUnboundedFactors S X
  let M := (injectiveQ X).obj I
  letI : HasShift ((DC X)ᵒᵖ × DerivedCategory.Plus X.Modules) ℤ := HasShift.leftProduct
  letI : HasShift ((Complex X)ᵒᵖ × InjectiveComplex X) ℤ := HasShift.leftProduct
  letI : HasShift ((Complex X)ᵒᵖ × Complex X) ℤ := HasShift.leftProduct
  letI := totalLeftCommShift sh X
  letI := prodLeftCommShift (𝟭 (Complex X)ᵒᵖ) (injectivePlus X).ι
  letI := prodLeftCommShift Q.op (injectiveQ X)
  letI : Lifting L W R F := ⟨γ⟩
  letI := unboundedLeftCommShift sh X
  letI := ambientFirstShift sh M
  letI := signedFirstCommShift sh I.obj
  letI : NatTrans.CommShift γ.hom ℤ :=
    NatTrans.commShift_iso_hom_of_localization L W ℤ R F
  constructor
  intro a
  apply NatTrans.ext
  funext A
  let P := ambientFirst F M
  let B := signedFirst S I.obj
  change ((Q.op ⋙ P).commShiftIso a).hom.app A ≫ (γ.hom.app (A, I))⟦a⟧' =
    γ.hom.app (A⟦a⟧, I) ≫ ((B ⋙ Q).commShiftIso a).hom.app A
  rw [Functor.commShiftIso_comp_hom_app, ambientFirstShift_hom_app,
    Functor.commShiftIso_comp_hom_app]
  have h := NatTrans.shift_app_comm γ.hom a (A, I)
  rw [Functor.commShiftIso_comp_hom_app] at h
  have hi : (((𝟭 (Complex X)ᵒᵖ).prod (injectivePlus X).ι).commShiftIso a).hom.app (A, I) =
      𝟙 (A⟦a⟧, I.obj) := by
    apply Prod.ext <;> rfl
  dsimp only [R, representativeHom] at h
  rw [Functor.commShiftIso_comp_hom_app, hi] at h
  erw [CategoryTheory.Functor.map_id, Category.id_comp, Functor.commShiftIso_comp_hom_app] at h
  simp only [Category.assoc] at h ⊢
  exact h

/-- The model isomorphism preserves the coefficient shift on the injective models. -/
theorem ambientSecondRepresentativeCommShift {H : InternalMaps.{u}} {S : SignedModel H}
    (sh : ShiftComparisons S) (A : Complex X) :
    letI := ambientSecondShift sh (DerivedCategory.Q.obj A)
    letI := signedSecondCommShift sh A
    NatTrans.CommShift (ambientSecondRepresentativeIso S A).hom ℤ := by
  let Q : Complex X ⥤ DC X := DerivedCategory.Q
  let L := homLocalization X
  let W := sheafHomProperty X
  let F := derivedHomUnbounded S X
  let R := representativeHom S X
  let γ := derivedHomUnboundedFactors S X
  letI : HasShift ((DC X)ᵒᵖ × DerivedCategory.Plus X.Modules) ℤ := HasShift.rightProduct
  letI : HasShift ((Complex X)ᵒᵖ × InjectiveComplex X) ℤ := HasShift.rightProduct
  letI : HasShift ((Complex X)ᵒᵖ × Complex X) ℤ := HasShift.rightProduct
  letI := totalRightCommShift sh X
  letI := prodRightCommShift (𝟭 (Complex X)ᵒᵖ) (injectivePlus X).ι
  letI := prodRightCommShift Q.op (injectiveQ X)
  letI : Lifting L W R F := ⟨γ⟩
  letI := unboundedRightCommShift sh X
  letI := ambientSecondShift sh (Q.obj A)
  letI := signedSecondCommShift sh A
  letI : NatTrans.CommShift γ.hom ℤ :=
    NatTrans.commShift_iso_hom_of_localization L W ℤ R F
  constructor
  intro a
  apply NatTrans.ext
  funext I
  let P := ambientSecond F (Q.obj A)
  let B := signedSecond S A
  let U := (injectivePlus X).ι
  change ((injectiveQ X ⋙ P).commShiftIso a).hom.app I ≫ (γ.hom.app (op A, I))⟦a⟧' =
    γ.hom.app (op A, I⟦a⟧) ≫ ((U ⋙ B ⋙ Q).commShiftIso a).hom.app I
  rw [Functor.commShiftIso_comp_hom_app, ambientSecondShift_hom_app,
    Functor.commShiftIso_comp_hom_app]
  have h := NatTrans.shift_app_comm γ.hom a (op A, I)
  rw [Functor.commShiftIso_comp_hom_app] at h
  dsimp only [R, representativeHom] at h
  rw [Functor.commShiftIso_comp_hom_app, Functor.commShiftIso_comp_hom_app] at h
  rw [Functor.commShiftIso_comp_hom_app]
  simp only [Category.assoc] at h ⊢
  exact h

end RepresentativeShifts

export Specs.SchemeFoundations.DerivedSheafHomLocalizedModels
  (DC InjectiveComplex LocalizedModel boundedQ injectiveQ modelPlus boundedShift injectiveShift
    signedFirst signedSecond ambientFirst ambientSecond ambientFirstIso ambientSecondIso)

end SchemeFoundations.DerivedSheafHom.LocalizedModels

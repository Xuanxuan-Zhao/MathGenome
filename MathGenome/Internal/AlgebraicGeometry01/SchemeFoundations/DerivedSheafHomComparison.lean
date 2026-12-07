import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.DerivedSheafHomComparison
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedSheafHomCochains
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedSheafHomLocalization
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedSchemeSections
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
import Mathlib.Algebra.Homology.ShortComplex.Linear
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Homology.DerivedCategory.Fractions
import Mathlib.CategoryTheory.Center.Linear
import Batteries.Tactic.OpenPrivate

noncomputable section

set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AdvancedHomologicalAlgebra.SheafTheory
open AdvancedHomologicalAlgebra.AcyclicTermComparison
open CategoryTheory.Functor
open CochainComplex.HomComplex
open CategoryTheory.Pretriangulated CategoryTheory.Pretriangulated.Opposite

universe u

namespace SchemeFoundations.DerivedSheafHom.Comparison

open Specs.SchemeFoundations.DerivedSheafHomCochains
open Specs.SchemeFoundations.DerivedSheafHomLocalization hiding constructionType
open Specs.SchemeFoundations.DerivedSheafHomComparison
open SchemeFoundations.DerivedSchemeSections (sections baseScalars)
open SchemeFoundations.LineBundleSpecs (internalHom)

attribute [local instance] HasDerivedCategory.standard

variable {X : Scheme.{u}}

private def productSections (U : X.Opens) {ι : Type} (F : ι → X.Modules) :
    (sections U).obj (∏ᶜ F) ≅ ModuleCat.of Γ(X, U) (∀ i, (sections U).obj (F i)) :=
  let E := SheafOfModules.evaluation X.ringCatSheaf (op U)
  PreservesProduct.iso E F ≪≫ ModuleCat.piIsoPi (fun i => E.obj (F i))

private lemma productSections_apply (U : X.Opens) {ι : Type} (F : ι → X.Modules)
    (x : (sections U).obj (∏ᶜ F)) (i : ι) :
    (productSections U F).hom x i = (Pi.π F i).app U x := by
  let E := SheafOfModules.evaluation X.ringCatSheaf (op U)
  change ((PreservesProduct.iso E _).hom ≫ (ModuleCat.piIsoPi _).hom) x i =
    (E.map (Pi.π F i)) x
  have h := calc
    (PreservesProduct.iso E F).hom ≫
        (ModuleCat.piIsoPi _).hom ≫ ModuleCat.ofHom (LinearMap.proj i) =
      (PreservesProduct.iso E F).hom ≫ Pi.π _ i := by rw [ModuleCat.piIsoPi_hom_ker_subtype]
    _ = E.map (Pi.π _ i) := piComparison_comp_π _ _ _
  exact congr($h x)

private theorem flasque_of_iso {M N : X.Modules} (e : M ≅ N)
    (hN : IsFlasque X.ringCatSheaf N) : IsFlasque X.ringCatSheaf M := by
  intro V W h x
  obtain ⟨y, hy⟩ := hN V W h (e.hom.app V x)
  refine ⟨e.inv.app W y, ?_⟩
  have hn := PresheafOfModules.naturality_apply e.inv.val (homOfLE h).op y
  change e.inv.app V (N.val.map (homOfLE h).op y) =
    M.val.map (homOfLE h).op (e.inv.app W y) at hn
  rw [← hn, hy]
  have he := congrArg (fun f : M ⟶ M => f.app V x) e.hom_inv_id
  exact he

private theorem flasque_product {ι : Type} (F : ι → X.Modules)
    (hF : ∀ i, IsFlasque X.ringCatSheaf (F i)) :
    IsFlasque X.ringCatSheaf (∏ᶜ F) := by
  classical
  intro V W h x
  let j := (homOfLE h).op
  let eV := productSections V F
  let eW := productSections W F
  choose y hy using fun i => hF i V W h (eV.hom x i)
  refine ⟨eW.inv y, eV.toLinearEquiv.injective ?_⟩
  funext i
  have hW : (Pi.π F i).app W (eW.inv y) = y i := by
    rw [← productSections_apply W F (eW.inv y) i]
    exact congrArg (fun z : ∀ i, (sections W).obj (F i) => z i)
      (eW.toLinearEquiv.apply_symm_apply y)
  have hn := PresheafOfModules.naturality_apply (Pi.π F i).val j (eW.inv y)
  change (productSections V F).hom ((∏ᶜ F).val.map j (eW.inv y)) i =
    (productSections V F).hom x i
  rw [productSections_apply V F]
  exact hn.trans ((congrArg (fun z => (F i).val.map j z) hW).trans (hy i))

private theorem modelTermFlasque (h : flasqueHomType.{u}) {H : InternalMaps.{u}}
    (S : SignedModel H) (A : Complex X) (I : InjectiveComplex X) (r : ℤ) :
    IsFlasque X.ringCatSheaf ((totalObj S A I.obj).X r) := by
  let F : Triplet r → X.Modules := fun t => internalHom (A.X t.p) (I.obj.X t.q)
  have hf : ∀ t, IsFlasque X.ringCatSheaf (F t) := fun t =>
    h X (A.X t.p) (I.obj.X t.q) (I.property.2 t.q)
  exact flasque_of_iso (S.degreeIso A I.obj r) (flasque_product F hf)

private theorem sectionRightComparison (U : X.Opens) (M : X.Modules)
    (hM : IsFlasque X.ringCatSheaf M) : rightAcyclic (sections U) M := by
  let C := X.Modules
  let R := ModuleCat.{u} Γ(X, U)
  let F := sections U
  let S := HomotopyCategory.Plus.singleFunctor C 0
  let T := DerivedCategory.Plus.singleFunctor C 0
  let e : S ⋙ DerivedCategory.Plus.Qh ≅ T :=
    ((FullyFaithful.ofFullyFaithful DerivedCategory.Plus.ι).whiskeringRight C).preimageIso
      (DerivedCategory.singleFunctorIsoCompQh C 0).symm
  apply (rightVanishing C R F M).mpr
  intro n
  let H := DerivedCategory.Plus.homologyFunctor R ((n + 1 : ℕ) : ℤ)
  exact (AdvancedHomologicalAlgebra.SheafCohomology.flasque X.ringCatSheaf U M hM n).of_iso
    (H.mapIso (F.rightDerivedFunctorPlus.mapIso (e.app M))).symm

theorem derivedUnit_conditional (h : flasqueHomType.{u}) : derivedUnitType.{u} := by
  intro H S X U A I
  let K := (modelPlus S X).obj (op A, I)
  let F := sections U
  change IsIso (F.rightDerivedFunctorPlusUnit.app K)
  have hAcyclic (n : ℤ) := sectionRightComparison U _ (modelTermFlasque h S A.obj I n)
  have hK := rightComparison X.Modules (ModuleCat.{u} Γ(X, U)) F
    ((HomotopyCategory.Plus.quotient X.Modules).obj K) hAcyclic
  letI : IsIso (F.rightDerivedFunctorPlusUnith.app
    ((HomotopyCategory.Plus.quotient X.Modules).obj K)) := hK
  simp only [Functor.rightDerivedFunctorPlusUnit_app]
  infer_instance

theorem modelSectionMap_isIso (h : flasqueHomType.{u}) {H : InternalMaps.{u}}
    {S : SignedModel H} (D : LocalizedModel S) (U : X.Opens) (A : BoundedComplex X)
    (I : InjectiveComplex X) (r : ℤ) : IsIso (modelSectionMap D U A I r) := by
  haveI := derivedUnit_conditional h S U A I
  unfold modelSectionMap
  infer_instance

/-- Hypercohomology with coefficients in the affine base ring is the
restriction of scalars of section-ring hypercohomology. -/
def baseHypercohomologyIso {R : CommRingCat.{u}} (p : X ⟶ Spec R) (U : X.Opens) (r : ℤ) :
    baseHypercohomology p U r ≅ hypercohomology U r ⋙ baseScalars p U := by
  let F := baseScalars p U
  let T := AdvancedHomologicalAlgebra.ExactFunctorLocalization.plusFunctor F
  let H := DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} R) r
  let e : T ⋙ H ≅ DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} Γ(X, U)) r ⋙ F :=
    isoWhiskerLeft DerivedCategory.Plus.ι
      (AdvancedHomologicalAlgebra.ExactFunctorLocalization.cohomologyIso F r)
  exact isoWhiskerRight (DerivedSchemeSections.derivedBaseSectionsIso p U) H ≪≫
    Functor.associator _ _ _ ≪≫ isoWhiskerLeft _ e ≪≫ (Functor.associator _ _ _).symm

section ScalarAction

open CategoryTheory.Preadditive

private abbrev restrictGlobal (V : X.Opens) : Γ(X, (⊤ : X.Opens)) ⟶ Γ(X, V) :=
  X.presheaf.map (homOfLE le_top).op

private def globalScalar (M : X.Modules) (r : Γ(X, (⊤ : X.Opens))) : M ⟶ M :=
  ⟨{
    app V := ModuleCat.ofHom
      { toFun := fun x => restrictGlobal V.unop r • x
        map_add' := fun x y => smul_add _ x y
        map_smul' := fun s x => by
          let z : Γ(M, V.unop) := x
          let a : Γ(X, V.unop) := s
          change restrictGlobal V.unop r • (a • z) = a • (restrictGlobal V.unop r • z)
          exact smul_comm _ _ _ }
    naturality := fun {V W} f => by
      apply ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
      let z : Γ(M, V.unop) := x
      change restrictGlobal W.unop r • (show Γ(M, W.unop) from M.val.map f z) =
        (show Γ(M, W.unop) from M.val.map f (restrictGlobal V.unop r • z))
      rw [M.val.map_smul]
      have e : (homOfLE (show W.unop ≤ ⊤ from le_top)).op =
          (homOfLE (show V.unop ≤ ⊤ from le_top)).op ≫ f := Subsingleton.elim _ _
      have hr : restrictGlobal W.unop r =
          X.presheaf.map f (restrictGlobal V.unop r) :=
        congr($((X.presheaf.congr_map e).trans (X.presheaf.map_comp _ _)) r)
      rw [hr]
      rfl }⟩

/-- Multiplication by a global scalar as a natural endomorphism of the
identity on the category of structure-sheaf modules. -/
def sectionRingToCenter (X : Scheme.{u}) : Γ(X, (⊤ : X.Opens)) →+* CatCenter X.Modules where
  toFun r := .of
    { app := fun M => globalScalar M r
      naturality := fun _ _ f => by
        ext U x
        exact (f.app_smul (restrictGlobal U r) x).symm }
  map_zero' := by
    ext M U x
    change restrictGlobal U 0 • x = 0
    rw [map_zero, zero_smul]
  map_one' := by
    ext M U x
    change restrictGlobal U 1 • x = x
    rw [map_one, one_smul]
  map_add' r s := by
    ext M U x
    change restrictGlobal U (r + s) • x =
      restrictGlobal U r • x + restrictGlobal U s • x
    rw [_root_.map_add, add_smul]
  map_mul' r s := by
    ext M U x
    change restrictGlobal U (r * s) • x = restrictGlobal U r • (restrictGlobal U s • x)
    rw [map_mul, mul_smul]

/-- The action on sheaf-module morphisms induced by the actual global
section ring. Mathlib transports this linear structure through localization. -/
@[instance_reducible] def sectionsLinear (X : Scheme.{u}) : Linear Γ(X, ⊤) X.Modules :=
  Linear.ofRingMorphism (sectionRingToCenter X)

theorem sectionsLinear_action (X : Scheme.{u}) : ScalarOnMaps X (sectionsLinear X) := by
  intro A B f r V x
  change f.app V (restrictGlobal V r • x) = _
  exact f.app_smul _ _

end ScalarAction

theorem scalarAction_conditional : scalarActionType.{u} :=
  fun X => ⟨sectionsLinear X, sectionsLinear_action X⟩

theorem baseChange_conditional : baseChangeType.{u} :=
  fun p U r => ⟨baseHypercohomologyIso p U r⟩

private def sourceOpenModel (U : X.Opens) (A : BoundedComplex X) :
    (onOpenDerived U).obj (DerivedCategory.Bounded.ι.obj ((boundedQ X).obj A)) ≅
      DerivedCategory.Q.obj ((onOpenComplex U).obj A.obj) :=
  (onOpen U).mapDerivedCategoryFactors.app A.obj

private def targetOpenModel (U : X.Opens) (I : InjectiveComplex X) :
    (onOpenDerived U).obj (DerivedCategory.Plus.ι.obj ((injectiveQ X).obj I)) ≅
      DerivedCategory.Q.obj ((onOpenComplex U).obj I.obj) :=
  (onOpenDerived U).mapIso ((DerivedCategory.Plus.QCompιIso _).app ⟨I.obj, I.property.1⟩) ≪≫
    (onOpen U).mapDerivedCategoryFactors.app I.obj

open CategoryTheory.Preadditive in
private def transportMorphism (U : X.Opens) (A : BoundedComplex X)
    (I : InjectiveComplex X) (r : ℤ) :
    (DerivedCategory.Q.obj ((onOpenComplex U).obj A.obj) ⟶
      (DerivedCategory.Q.obj ((onOpenComplex U).obj I.obj))⟦r⟧) ≃+
    derivedMorphisms U ((boundedQ X).obj A) ((injectiveQ X).obj I) r where
  toFun f := (sourceOpenModel U A).hom ≫ f ≫ (shiftFunctor _ r).map (targetOpenModel U I).inv
  invFun f := (sourceOpenModel U A).inv ≫ f ≫ (shiftFunctor _ r).map (targetOpenModel U I).hom
  left_inv f := by
    simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id,
      Iso.inv_hom_id_assoc]
    rw [(shiftFunctor (DC U.toScheme) r).map_id, Category.comp_id]
  right_inv f := by
    simp only [Category.assoc, ← Functor.map_comp, Iso.hom_inv_id,
      Iso.hom_inv_id_assoc]
    rw [(shiftFunctor (DC U.toScheme) r).map_id, Category.comp_id]
  map_add' f g := by rw [add_comp, comp_add]

private def addEquivOfIso {P Q : AddCommGrpCat.{u}} (e : P ≅ Q) : P ≃+ Q where
  toFun := e.hom
  invFun := e.inv
  left_inv x := congr($e.hom_inv_id x)
  right_inv x := congr($e.inv_hom_id x)
  map_add' := e.hom.hom.map_add

/-- Apply the inverse of the acyclic-model unit, take the cohomology of the
ordinary Hom complex, and transport the resulting localized morphism. -/
def representativeEquiv (h : flasqueHomType.{u}) (E : ShiftedMorphisms.{u})
    {H : InternalMaps.{u}} {S : SignedModel H} (D : LocalizedModel S) (U : X.Opens)
    (A : BoundedComplex X) (I : InjectiveComplex X) (r : ℤ) :
    (hypercohomology U r).obj
        ((D.rHom X).obj (op ((boundedQ X).obj A), (injectiveQ X).obj I)) ≃+
      derivedMorphisms U ((boundedQ X).obj A) ((injectiveQ X).obj I) r := by
  letI := modelSectionMap_isIso h D U A I r
  letI := Localization.restrictedIsKInjective U I
  exact ((asIso (modelSectionMap D U A I r)).toLinearEquiv.symm.toAddEquiv.trans
      (addEquivOfIso (modelAbelianHomology S U A.obj I.obj r))).trans
    ((E.equiv ((onOpenComplex U).obj A.obj) ((onOpenComplex U).obj I.obj) r).trans
      (transportMorphism U A I r))

theorem representativeEquiv_onCocycle (h : flasqueHomType.{u}) (E : ShiftedMorphisms.{u})
    {H : InternalMaps.{u}} {S : SignedModel H} (D : LocalizedModel S) (U : X.Opens)
    (A : BoundedComplex X) (I : InjectiveComplex X) (r : ℤ)
    (z : Cocycle ((onOpenComplex U).obj A.obj) ((onOpenComplex U).obj I.obj) r) :
    let K := (onOpenComplex U).obj A.obj
    let L := (onOpenComplex U).obj I.obj
    let x := (modelAbelianHomology S U A.obj I.obj r).inv
      ((homologyAddEquiv K L r).symm (CohomologyClass.mk z))
    representativeEquiv h E D U A I r (modelSectionMap D U A I r x) =
      cocycleMorphism U A I r z := by
  dsimp only
  letI := modelSectionMap_isIso h D U A I r
  letI := Localization.restrictedIsKInjective U I
  let K := (onOpenComplex U).obj A.obj
  let L := (onOpenComplex U).obj I.obj
  let e := modelAbelianHomology S U A.obj I.obj r
  let q := (homologyAddEquiv K L r).symm (CohomologyClass.mk z)
  let m := (asIso (modelSectionMap D U A I r)).toLinearEquiv
  change transportMorphism U A I r (E.equiv K L r ((addEquivOfIso e) (m.symm (m (e.inv q))))) = _
  rw [m.symm_apply_apply]
  change transportMorphism U A I r (E.equiv K L r ((addEquivOfIso e) ((addEquivOfIso e).symm q))) = _
  rw [(addEquivOfIso e).apply_symm_apply, E.onCocycle]
  change (sourceOpenModel U A).hom ≫
      (DerivedCategory.Q.map (Cocycle.equivHomShift.symm z) ≫
        (DerivedCategory.Q.commShiftIso r).hom.app L) ≫
      (shiftFunctor _ r).map (targetOpenModel U I).inv = _
  simp only [cocycleMorphism, sourceOpenModel, targetOpenModel, Category.assoc]
  rfl


private def representativeQ (X : Scheme.{u}) :=
  (boundedQ X).op.prod (injectiveQ X)

private def sectionComparisonNatTrans {H : InternalMaps.{u}} {S : SignedModel H}
    (D : LocalizedModel S) (U : X.Opens) (r : ℤ) :
    modelPlus S X ⋙ (sections U).mapCochainComplexPlus ⋙ CochainComplex.Plus.ι _ ⋙
        HomologicalComplex.homologyFunctor _ (.up ℤ) r ⟶
      representativeQ X ⋙ D.rHom X ⋙ hypercohomology U r := by
  let F := sections U
  let P := modelPlus S X
  let R := ModuleCat.{u} Γ(X, U)
  let G := DerivedCategory.Plus.homologyFunctor R r
  let HH := DerivedCategory.homologyFunctor R r
  let Q := DerivedCategory.Plus.Q (C := R)
  let L := P ⋙ F.mapCochainComplexPlus
  exact whiskerLeft (L ⋙ CochainComplex.Plus.ι R) (DerivedCategory.homologyFunctorFactors R r).inv ≫
    whiskerLeft L (whiskerRight (DerivedCategory.Plus.QCompιIso R).inv HH) ≫
    whiskerLeft P (whiskerRight F.rightDerivedFunctorPlusUnit G) ≫
    whiskerRight (D.model X).inv (hypercohomology U r)

private theorem modelSectionMap_naturality {H : InternalMaps.{u}} {S : SignedModel H}
    (D : LocalizedModel S) (U : X.Opens) {A B : BoundedComplex X}
    {I J : InjectiveComplex X} (f : B ⟶ A) (g : I ⟶ J) (r : ℤ) :
    HomologicalComplex.homologyMap ((moduleSections U).map (totalMap S f.hom g.hom)) r ≫
        modelSectionMap D U B J r =
      modelSectionMap D U A I r ≫
        (hypercohomology U r).map ((D.rHom X).map (((boundedQ X).map f).op,
          (injectiveQ X).map g)) := by
  have h := (sectionComparisonNatTrans D U r).naturality
    (X := (op A, I)) (Y := (op B, J)) (f.op, g)
  change _ ≫ _ = _ ≫ _ at h
  simp only [sectionComparisonNatTrans, modelSectionMap, NatTrans.comp_app,
    whiskerLeft_app, whiskerRight_app, Category.assoc] at h ⊢
  exact h

private theorem modelAbelianHomology_naturality {H : InternalMaps.{u}} (S : SignedModel H)
    (U : X.Opens) {A B I J : Complex X} (f : B ⟶ A) (g : I ⟶ J) (r : ℤ) :
    (forget₂ (ModuleCat.{u} Γ(X, U)) AddCommGrpCat.{u}).map
        (HomologicalComplex.homologyMap ((moduleSections U).map (totalMap S f g)) r) ≫
      (modelAbelianHomology S U B J r).hom =
    (modelAbelianHomology S U A I r).hom ≫
      HomologicalComplex.homologyMap
        (ordinaryMap ((onOpenComplex U).map f) ((onOpenComplex U).map g)) r := by
  let F := forget₂ (ModuleCat.{u} Γ(X, U)) AddCommGrpCat.{u}
  let m := (moduleSections U).map (totalMap S f g)
  let L := HomologicalComplex.homologyFunctor AddCommGrpCat.{u} (.up ℤ) r
  have h := ShortComplex.mapHomologyIso_inv_naturality
    ((HomologicalComplex.shortComplexFunctor _ (.up ℤ) r).map m) F
  change F.map (HomologicalComplex.homologyMap m r) ≫
       (((moduleSections U).obj (totalObj S B J)).sc r |>.mapHomologyIso F).inv =
    _ ≫ L.map ((underlyingSections U).map (totalMap S f g)) at h
  simp only [modelAbelianHomology, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
  rw [← Category.assoc, h, Category.assoc, ← L.map_comp, S.section_naturality U f g, L.map_comp]
  rfl

@[reassoc]
private theorem sourceOpenModel_naturality (U : X.Opens) {A B : BoundedComplex X}
    (f : B ⟶ A) :
    (onOpenDerived U).map (DerivedCategory.Bounded.ι.map ((boundedQ X).map f)) ≫
      (sourceOpenModel U A).hom =
    (sourceOpenModel U B).hom ≫ DerivedCategory.Q.map ((onOpenComplex U).map f.hom) :=
  (onOpen U).mapDerivedCategoryFactors.hom.naturality f.hom

private theorem targetOpenModel_inv_naturality (U : X.Opens)
    {I J : InjectiveComplex X} (g : I ⟶ J) :
    DerivedCategory.Q.map ((onOpenComplex U).map g.hom) ≫ (targetOpenModel U J).inv =
      (targetOpenModel U I).inv ≫
        (onOpenDerived U).map (DerivedCategory.Plus.ι.map ((injectiveQ X).map g)) := by
  let P := (injectivePlus X).ιOfLE (show injectivePlus X ≤ CochainComplex.plus X.Modules
    from fun _ h => h.1)
  let e := DerivedCategory.Plus.QCompιIso X.Modules
  let F := onOpen U
  have h := e.inv.naturality (P.map g)
  change DerivedCategory.Q.map g.hom ≫ e.inv.app (P.obj J) =
    e.inv.app (P.obj I) ≫ DerivedCategory.Plus.ι.map ((injectiveQ X).map g) at h
  have h' := F.mapDerivedCategoryFactors.inv.naturality g.hom
  change DerivedCategory.Q.map ((onOpenComplex U).map g.hom) ≫
      F.mapDerivedCategoryFactors.inv.app J.obj =
    F.mapDerivedCategoryFactors.inv.app I.obj ≫ (onOpenDerived U).map (DerivedCategory.Q.map g.hom) at h'
  change DerivedCategory.Q.map ((onOpenComplex U).map g.hom) ≫
      (F.mapDerivedCategoryFactors.inv.app J.obj ≫ (onOpenDerived U).map (e.inv.app (P.obj J))) =
    (F.mapDerivedCategoryFactors.inv.app I.obj ≫ (onOpenDerived U).map (e.inv.app (P.obj I))) ≫ _
  rw [← Category.assoc, h', Category.assoc, ← Functor.map_comp, h, Functor.map_comp, Category.assoc]

theorem representativeEquiv_naturality (h : flasqueHomType.{u}) (E : ShiftedMorphisms.{u})
    {H : InternalMaps.{u}} {S : SignedModel H} (D : LocalizedModel S)
    (U : X.Opens) {A B : BoundedComplex X} {I J : InjectiveComplex X} (f : B ⟶ A) (g : I ⟶ J)
    (r : ℤ) (a : (hypercohomology U r).obj
        ((D.rHom X).obj (op ((boundedQ X).obj A), (injectiveQ X).obj I))) :
    representativeEquiv h E D U B J r
        ((hypercohomology U r).map ((D.rHom X).map (((boundedQ X).map f).op,
          (injectiveQ X).map g)) a) =
      (onOpenDerived U).map (DerivedCategory.Bounded.ι.map ((boundedQ X).map f)) ≫
        representativeEquiv h E D U A I r a ≫
        (shiftFunctor _ r).map ((onOpenDerived U).map
          (DerivedCategory.Plus.ι.map ((injectiveQ X).map g))) := by
  letI := modelSectionMap_isIso h D U A I r
  letI := modelSectionMap_isIso h D U B J r
  letI := Localization.restrictedIsKInjective U I
  letI := Localization.restrictedIsKInjective U J
  let u₁ := (asIso (modelSectionMap D U A I r)).toLinearEquiv
  let u₂ := (asIso (modelSectionMap D U B J r)).toLinearEquiv
  let e₁ := addEquivOfIso (modelAbelianHomology S U A.obj I.obj r)
  let e₂ := addEquivOfIso (modelAbelianHomology S U B.obj J.obj r)
  let m := HomologicalComplex.homologyMap ((moduleSections U).map (totalMap S f.hom g.hom)) r
  let o := HomologicalComplex.homologyMap
    (ordinaryMap ((onOpenComplex U).map f.hom) ((onOpenComplex U).map g.hom)) r
  let α := (onOpenDerived U).map (DerivedCategory.Bounded.ι.map ((boundedQ X).map f))
  let β := (onOpenDerived U).map (DerivedCategory.Plus.ι.map ((injectiveQ X).map g))
  let τ := shiftFunctor (DC U.toScheme) r
  let F := (hypercohomology U r).map ((D.rHom X).map
    (X := (op ((boundedQ X).obj A), (injectiveQ X).obj I))
    (Y := (op ((boundedQ X).obj B), (injectiveQ X).obj J))
    (((boundedQ X).map f).op, (injectiveQ X).map g))
  obtain ⟨x, rfl⟩ := u₁.surjective a
  have hu : u₂ (m x) = F (u₁ x) := congr($(modelSectionMap_naturality D U f g r) x)
  have he : e₂ (m x) = o (e₁ x) :=
    congr($(modelAbelianHomology_naturality S U f.hom g.hom r) x)
  rw [← hu]
  change transportMorphism U B J r (E.equiv _ _ r (e₂ (u₂.symm (u₂ (m x))))) =
    α ≫ transportMorphism U A I r (E.equiv _ _ r (e₁ (u₁.symm (u₁ x)))) ≫ τ.map β
  rw [u₁.symm_apply_apply, u₂.symm_apply_apply, he]
  dsimp only [o]
  rw [E.naturality]
  change (sourceOpenModel U B).hom ≫
      (DerivedCategory.Q.map ((onOpenComplex U).map f.hom) ≫ _ ≫
        τ.map (DerivedCategory.Q.map ((onOpenComplex U).map g.hom))) ≫
      τ.map (targetOpenModel U J).inv =
    α ≫ ((sourceOpenModel U A).hom ≫ _ ≫ τ.map (targetOpenModel U I).inv) ≫ τ.map β
  simp only [Category.assoc]
  rw [sourceOpenModel_naturality_assoc]
  rw [← Functor.map_comp, targetOpenModel_inv_naturality, Functor.map_comp]

theorem representativeComparison_conditional (h : flasqueHomType.{u})
    (e : shiftedMorphismsType.{u}) : representativeComparisonType.{u} := by
  obtain ⟨E⟩ := e
  intro H S D
  exact ⟨⟨representativeEquiv h E D, representativeEquiv_onCocycle h E D,
    representativeEquiv_naturality h E D⟩⟩

open private boundedQ_essSurj from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedSheafHomLocalizedModels in
private instance (X : Scheme.{u}) : (boundedQ X).EssSurj :=
  boundedQ_essSurj X

private instance (X : Scheme.{u}) : (injectiveQ X).EssSurj := by
  letI := Localization.injectiveQ_isLocalization X
  exact CategoryTheory.Localization.essSurj (injectiveQ X)
    (Specs.SchemeFoundations.DerivedSheafHomLocalizedModels.injectiveHomProperty X)

private theorem boundedQ_rightRoof {A B : BoundedComplex X}
    (f : (boundedQ X).obj A ⟶ (boundedQ X).obj B) :
    ∃ (K : BoundedComplex X) (s : K ⟶ A) (g : K ⟶ B),
      IsIso ((boundedQ X).map s) ∧ (boundedQ X).map s ≫ f = (boundedQ X).map g := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := A.property
  obtain ⟨c, hc⟩ := B.property.1
  letI : A.obj.IsStrictlyGE (min a c) := A.obj.isStrictlyGE_of_ge _ _ (min_le_left ..)
  letI : B.obj.IsStrictlyGE (min a c) := B.obj.isStrictlyGE_of_ge _ _ (min_le_right ..)
  obtain ⟨K, hl, hh, s, hs, g, he⟩ := DerivedCategory.right_fac_of_isStrictlyLE_of_isStrictlyGE
    (X := A.obj) (Y := B.obj) (min a c) b (DerivedCategory.Bounded.ι.map f)
  let K' : BoundedComplex X := ⟨K, ⟨_, hl⟩, ⟨_, hh⟩⟩
  let s' : K' ⟶ A := (bounded X).homMk s
  let g' : K' ⟶ B := (bounded X).homMk g
  refine ⟨K', s', g', ?_, ?_⟩
  · haveI : IsIso (DerivedCategory.Bounded.ι.map ((boundedQ X).map s')) := hs
    exact isIso_of_reflects_iso _ DerivedCategory.Bounded.ι
  · apply DerivedCategory.Bounded.ι.map_injective
    rw [Functor.map_comp]
    change DerivedCategory.Q.map s ≫ DerivedCategory.Bounded.ι.map f = DerivedCategory.Q.map g
    rw [he, IsIso.hom_inv_id_assoc]

private instance (X : Scheme.{u}) : (representativeQ X).EssSurj where
  mem_essImage p := by
    let e₁ := (boundedQ X).objObjPreimageIso p.1.unop
    let e₂ := (injectiveQ X).objObjPreimageIso p.2
    exact ⟨(op ((boundedQ X).objPreimage p.1.unop), (injectiveQ X).objPreimage p.2),
      ⟨(Iso.op e₁.symm).prod e₂⟩⟩

private theorem representativeQ_leftRoof
    (A B : (BoundedComplex X)ᵒᵖ × InjectiveComplex X)
    (f : (representativeQ X).obj A ⟶ (representativeQ X).obj B) :
    ∃ (K : (BoundedComplex X)ᵒᵖ × InjectiveComplex X) (g : A ⟶ K) (s : B ⟶ K),
      IsIso ((representativeQ X).map s) ∧ f ≫ (representativeQ X).map s = (representativeQ X).map g := by
  obtain ⟨K, s, g, hs, he⟩ := boundedQ_rightRoof f.1.unop
  obtain ⟨j, hj⟩ := (injectiveQ X).map_surjective f.2
  refine ⟨(op K, B.2), (g.op, j), (s.op, 𝟙 _), ?_, ?_⟩
  · apply (isIso_prod_iff _ _).mpr
    exact ⟨inferInstanceAs (IsIso (((boundedQ X).map s).op)),
      inferInstanceAs (IsIso ((injectiveQ X).map (𝟙 B.2)))⟩
  · apply Prod.hom_ext
    · exact congrArg Quiver.Hom.op he
    · let f₂ : (injectiveQ X).obj A.2 ⟶ (injectiveQ X).obj B.2 := f.2
      change f₂ ≫ (injectiveQ X).map (𝟙 B.2) = (injectiveQ X).map j
      rw [(injectiveQ X).map_id, Category.comp_id]
      exact hj.symm

section Descent

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
variable (L : C ⥤ D) [L.EssSurj] {F G : D ⥤ E} (e : L ⋙ F ≅ L ⋙ G)
variable (roof : ∀ (A B : C) (f : L.obj A ⟶ L.obj B),
  ∃ (K : C) (g : A ⟶ K) (s : B ⟶ K), IsIso (L.map s) ∧ f ≫ L.map s = L.map g)

omit [L.EssSurj] in
include roof in
private theorem iso_naturality_on_image {A B : C} (f : L.obj A ⟶ L.obj B) :
    F.map f ≫ e.hom.app B = e.hom.app A ≫ G.map f := by
  obtain ⟨K, g, s, hs, h⟩ := roof A B f
  have hg := e.hom.naturality g
  have hS := e.hom.naturality s
  change F.map (L.map g) ≫ e.hom.app K = e.hom.app A ≫ G.map (L.map g) at hg
  change F.map (L.map s) ≫ e.hom.app K = e.hom.app B ≫ G.map (L.map s) at hS
  apply (cancel_mono (G.map (L.map s))).mp
  rw [Category.assoc, ← hS, ← Functor.map_comp_assoc, h, hg, Category.assoc,
    ← Functor.map_comp, h]

include roof in
/-- An isomorphism specified naturally on representatives descends when
every morphism between representatives is a left fraction. -/
private def descendIso : F ≅ G :=
  NatIso.ofComponents (fun d =>
    F.mapIso (L.objObjPreimageIso d).symm ≪≫ e.app (L.objPreimage d) ≪≫
      G.mapIso (L.objObjPreimageIso d))
    (fun {d d'} f => by
      let a := L.objObjPreimageIso d
      let b := L.objObjPreimageIso d'
      have h := iso_naturality_on_image L e roof (a.hom ≫ f ≫ b.inv)
      change F.map f ≫ (F.map b.inv ≫ e.hom.app _ ≫ G.map b.hom) =
        (F.map a.inv ≫ e.hom.app _ ≫ G.map a.hom) ≫ G.map f
      calc
        _ = F.map a.inv ≫ (F.map (a.hom ≫ f ≫ b.inv) ≫ e.hom.app _) ≫ G.map b.hom := by
          simp only [Functor.map_comp, Category.assoc]
          rw [← F.map_comp_assoc a.inv a.hom, a.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
        _ = F.map a.inv ≫ (e.hom.app _ ≫ G.map (a.hom ≫ f ≫ b.inv)) ≫ G.map b.hom := by rw [h]
        _ = _ := by
          simp only [Functor.map_comp, Category.assoc]
          rw [← G.map_comp b.inv b.hom, b.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id])

include roof in
private theorem descendIso_hom_app (A : C) :
    (descendIso L e roof).hom.app (L.obj A) = e.hom.app A := by
  let a := L.objObjPreimageIso (L.obj A)
  change F.map a.inv ≫ e.hom.app _ ≫ G.map a.hom = _
  rw [← iso_naturality_on_image L e roof a.hom, ← Functor.map_comp_assoc,
    Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]

end Descent

open CategoryTheory.Preadditive in
private def morphismsFunctor (U : X.Opens) (r : ℤ) :
    (DerivedCategory.Bounded X.Modules)ᵒᵖ × DerivedCategory.Plus X.Modules ⥤ AddCommGrpCat.{u + 1} where
  obj p := AddCommGrpCat.of (derivedMorphisms U p.1.unop p.2 r)
  map {p q} f :=
    let a := (onOpenDerived U).map (DerivedCategory.Bounded.ι.map f.1.unop)
    let b := (shiftFunctor _ r).map ((onOpenDerived U).map (DerivedCategory.Plus.ι.map f.2))
    AddCommGrpCat.ofHom
      { toFun := fun z => a ≫ z ≫ b
        map_zero' := by rw [zero_comp, comp_zero]
        map_add' := fun z w => by rw [add_comp, comp_add] }
  map_id p := by
    ext z
    change (onOpenDerived U).map (DerivedCategory.Bounded.ι.map (𝟙 p.1.unop)) ≫ z ≫
      (shiftFunctor _ r).map ((onOpenDerived U).map (DerivedCategory.Plus.ι.map (𝟙 p.2))) = z
    simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  map_comp {p q w} f g := by
    ext z
    change (onOpenDerived U).map (DerivedCategory.Bounded.ι.map (g.1.unop ≫ f.1.unop)) ≫ z ≫
        (shiftFunctor _ r).map ((onOpenDerived U).map (DerivedCategory.Plus.ι.map (f.2 ≫ g.2))) =
      (onOpenDerived U).map (DerivedCategory.Bounded.ι.map g.1.unop) ≫
        ((onOpenDerived U).map (DerivedCategory.Bounded.ι.map f.1.unop) ≫ z ≫
          (shiftFunctor _ r).map ((onOpenDerived U).map (DerivedCategory.Plus.ι.map f.2))) ≫
        (shiftFunctor _ r).map ((onOpenDerived U).map (DerivedCategory.Plus.ι.map g.2))
    simp only [CategoryTheory.Functor.map_comp, Category.assoc]

private def hypercohomologyAbelian {H : InternalMaps.{u}} {S : SignedModel H}
    (D : LocalizedModel S) (U : X.Opens) (r : ℤ) :=
  D.rHom X ⋙ hypercohomology U r ⋙ forget₂ (ModuleCat.{u} Γ(X, U)) AddCommGrpCat.{u} ⋙
    AddCommGrpCat.uliftFunctor.{u + 1, u}

private def representativeIso {H : InternalMaps.{u}} {S : SignedModel H} {D : LocalizedModel S}
    (E : RepresentativeComparison D) (U : X.Opens) (r : ℤ) :
    representativeQ X ⋙ hypercohomologyAbelian D U r ≅
      representativeQ X ⋙ morphismsFunctor U r :=
  NatIso.ofComponents
    (fun p =>
      let e := AddEquiv.ulift.trans (E.equiv U p.1.unop p.2 r)
      { hom := AddCommGrpCat.ofHom e.toAddMonoidHom
        inv := AddCommGrpCat.ofHom e.symm.toAddMonoidHom
        hom_inv_id := by ext z; exact e.symm_apply_apply z
        inv_hom_id := by ext z; exact e.apply_symm_apply z })
    (fun {p q} f => by
      ext z
      exact E.naturality U f.1.unop f.2 r z.down)

/-- The natural additive comparison in the two localized arguments. -/
def additiveComparison {H : InternalMaps.{u}} {S : SignedModel H} {D : LocalizedModel S}
    (E : RepresentativeComparison D) (U : X.Opens) (r : ℤ) :
    hypercohomologyAbelian D U r ≅ morphismsFunctor U r :=
  descendIso (representativeQ X) (representativeIso E U r) representativeQ_leftRoof

theorem additiveComparison_onRepresentatives {H : InternalMaps.{u}} {S : SignedModel H}
    {D : LocalizedModel S} (E : RepresentativeComparison D) (U : X.Opens)
    (A : BoundedComplex X) (I : InjectiveComplex X) (r : ℤ)
    (z : (hypercohomology U r).obj
      ((D.rHom X).obj (op ((boundedQ X).obj A), (injectiveQ X).obj I))) :
    (additiveComparison E U r).hom.app (op ((boundedQ X).obj A), (injectiveQ X).obj I) (ULift.up z) =
      E.equiv U A I r z :=
  congr($(descendIso_hom_app (representativeQ X) (representativeIso E U r)
    representativeQ_leftRoof (op A, I)) (ULift.up z))

private lemma scalarOnSubopen (U : X.Opens) (V : U.toScheme.Opens) (a : Γ(X, U)) :
    (U.ι.appIso V).inv (restrictGlobal V (U.topIso.inv a)) =
      X.presheaf.map (homOfLE (U.ι_image_le V)).op a := by
  rw [U.ι_appIso]
  change U.toScheme.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op
    (X.presheaf.map (eqToHom U.ι_image_top).op a) = _
  let i := (eqToHom U.ι_image_top).op
  let j := U.ι.opensFunctor.op.map (homOfLE (show V ≤ ⊤ from le_top)).op
  change X.presheaf.map j (X.presheaf.map i a) = _
  have hj : i ≫ j = (homOfLE (U.ι_image_le V)).op := Subsingleton.elim _ _
  rw [← hj, X.presheaf.map_comp]
  rfl

open SchemeFoundations.LineBundleSpecs (HomOn homToSheaf) in
private theorem sectionIso_smul {H : InternalMaps.{u}} (S : SignedModel H)
    (U : X.Opens) (A B : Complex X) (r : ℤ) (a : Γ(X, U)) (x : Γ((totalObj S A B).X r, U)) :
    letI := sectionsLinear U.toScheme
    let z : Cochain ((onOpenComplex U).obj A) ((onOpenComplex U).obj B) r :=
      (S.sectionIso U A B).hom.f r x
    (S.sectionIso U A B).hom.f r (a • x) = (U.topIso.inv a) • z := by
  letI := sectionsLinear U.toScheme
  apply Cochain.ext
  intro p q hpq
  let t : Triplet r := ⟨p, q, hpq⟩
  obtain ⟨v, hv, h⟩ := S.section_component U A B r t x
  obtain ⟨w, hw, h'⟩ := S.section_component U A B r t (a • x)
  let M := A.X p
  let N := B.X q
  haveI : IsIso (homToSheaf M N) := LineBundles.homSections X M N
  let e := (PresheafOfModules.evaluation X.ringCatSheaf.obj (op U)).mapIso
    (asIso (homToSheaf M N))
  have hEq : w = a • v := e.toLinearEquiv.injective (by
    change (homToSheaf M N).app (op U) w = (homToSheaf M N).app (op U) (a • v)
    rw [← hw, ((homToSheaf M N).app (op U)).hom.map_smul, ← hv]
    exact (S.π A B t).app_smul a x)
  rw [Cochain.smul_v]
  ext V y
  rw [sectionsLinear_action U.toScheme]
  change (Cochain.v ((S.sectionIso U A B).hom.f r (a • x)) t.p t.q t.hpq).app V y =
    restrictGlobal V (U.topIso.inv a) •
      (Cochain.v ((S.sectionIso U A B).hom.f r x) t.p t.q t.hpq).app V y
  rw [h' V y, h V y, hEq]
  let j : Over U := Over.mk (homOfLE (U.ι_image_le V))
  let z : Γ(N, U.ι ''ᵁ V) := v.val.apply j ((M.restrictAppIso U.ι V).hom y)
  change (N.restrictAppIso U.ι V).inv
      (X.presheaf.map (homOfLE (U.ι_image_le V)).op a • z) =
    restrictGlobal V (U.topIso.inv a) • (N.restrictAppIso U.ι V).inv z
  rw [← scalarOnSubopen U V]
  rfl

private theorem sectionIso_smulMap {H : InternalMaps.{u}} (S : SignedModel H)
    (U : X.Opens) (A B : Complex X) (a : Γ(X, U)) :
    letI := sectionsLinear U.toScheme
    let K := (moduleSections U).obj (totalObj S A B)
    let F := forget₂ (ModuleCat.{u} Γ(X, U)) AddCommGrpCat.{u}
    (F.mapHomologicalComplex (.up ℤ)).map (a • 𝟙 K) ≫ (S.sectionIso U A B).hom =
      (S.sectionIso U A B).hom ≫ ordinaryMap (𝟙 ((onOpenComplex U).obj A))
        (U.topIso.inv a • 𝟙 ((onOpenComplex U).obj B)) := by
  letI := sectionsLinear U.toScheme
  dsimp only
  apply HomologicalComplex.Hom.ext
  funext r
  apply AddCommGrpCat.ext
  intro x
  let x' : Γ((totalObj S A B).X r, U) := x
  let z := (S.sectionIso U A B).hom.f r x'
  change (S.sectionIso U A B).hom.f r (a • x') =
    ((Cochain.ofHom (𝟙 ((onOpenComplex U).obj A))).comp z (zero_add r)).comp
      (Cochain.ofHom (U.topIso.inv a • 𝟙 ((onOpenComplex U).obj B))) (add_zero r)
  rw [sectionIso_smul, Cochain.id_comp, Cochain.ofHom_smul, Cochain.comp_smul, Cochain.comp_id]

private lemma moduleHomologyMap_smul_id {R : CommRingCat.{u}}
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (a : R) (r : ℤ) :
    HomologicalComplex.homologyMap (a • 𝟙 K) r = a • 𝟙 (K.homology r) := by
  let L := HomologicalComplex.shortComplexFunctor (ModuleCat.{u} R) (.up ℤ) r
  change ShortComplex.homologyMap (L.map (a • 𝟙 K)) = _
  have h : L.map (a • 𝟙 K) = a • 𝟙 (L.obj K) := by ext <;> rfl
  rw [h, ShortComplex.homologyMap_smul, ShortComplex.homologyMap_id]
  rfl

private theorem modelAbelianHomology_smul {H : InternalMaps.{u}} (S : SignedModel H)
    (U : X.Opens) (A B : Complex X) (r : ℤ) (a : Γ(X, U))
    (x : ((moduleSections U).obj (totalObj S A B)).homology r) :
    letI := sectionsLinear U.toScheme
    (modelAbelianHomology S U A B r).hom (a • x) =
      HomologicalComplex.homologyMap (ordinaryMap (𝟙 ((onOpenComplex U).obj A))
        (U.topIso.inv a • 𝟙 ((onOpenComplex U).obj B))) r
        ((modelAbelianHomology S U A B r).hom x) := by
  letI := sectionsLinear U.toScheme
  let K := (moduleSections U).obj (totalObj S A B)
  let F := forget₂ (ModuleCat.{u} Γ(X, U)) AddCommGrpCat.{u}
  let L := HomologicalComplex.homologyFunctor AddCommGrpCat.{u} (.up ℤ) r
  let m : K ⟶ K := a • 𝟙 K
  let m' := ordinaryMap (𝟙 ((onOpenComplex U).obj A))
        (U.topIso.inv a • 𝟙 ((onOpenComplex U).obj B))
  let e := modelAbelianHomology S U A B r
  have h := ShortComplex.mapHomologyIso_inv_naturality
    ((HomologicalComplex.shortComplexFunctor _ (.up ℤ) r).map m) F
  change F.map (HomologicalComplex.homologyMap m r) ≫ ((K.sc r).mapHomologyIso F).inv =
    _ ≫ L.map ((F.mapHomologicalComplex (.up ℤ)).map m) at h
  have he : F.map (HomologicalComplex.homologyMap m r) ≫ e.hom =
      e.hom ≫ L.map m' := by
    simp only [e, modelAbelianHomology, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
      Category.assoc]
    rw [← Category.assoc, h, Category.assoc, ← L.map_comp, sectionIso_smulMap S U A B a,
      L.map_comp]
  have hx : HomologicalComplex.homologyMap m r x = a • x := by
    dsimp only [m]
    rw [moduleHomologyMap_smul_id]
    rfl
  exact hx ▸ congr($he x)

private theorem representativeEquiv_smul (h : flasqueHomType.{u}) (E : ShiftedMorphisms.{u})
    {H : InternalMaps.{u}} {S : SignedModel H} (D : LocalizedModel S) (U : X.Opens)
    (A : BoundedComplex X) (I : InjectiveComplex X) (r : ℤ) (a : Γ(X, U))
    (x : (hypercohomology U r).obj
      ((D.rHom X).obj (op ((boundedQ X).obj A), (injectiveQ X).obj I))) :
    letI := sectionsLinear U.toScheme
    representativeEquiv h E D U A I r (a • x) =
      U.topIso.inv a • representativeEquiv h E D U A I r x := by
  letI := sectionsLinear U.toScheme
  letI := modelSectionMap_isIso h D U A I r
  letI := Localization.restrictedIsKInjective U I
  let K := (onOpenComplex U).obj A.obj
  let L := (onOpenComplex U).obj I.obj
  let u := (asIso (modelSectionMap D U A I r)).toLinearEquiv
  let e := modelAbelianHomology S U A.obj I.obj r
  let τ := shiftFunctor (DC U.toScheme) r
  change transportMorphism U A I r (E.equiv K L r (e.hom (u.symm (a • x)))) =
    U.topIso.inv a • transportMorphism U A I r (E.equiv K L r (e.hom (u.symm x)))
  rw [u.symm.map_smul, modelAbelianHomology_smul S U A.obj I.obj r a,
    E.naturality (𝟙 K) (U.topIso.inv a • 𝟙 L)]
  change (sourceOpenModel U A).hom ≫
      (DerivedCategory.Q.map (𝟙 K) ≫ E.equiv K L r (e.hom (u.symm x)) ≫
        τ.map (DerivedCategory.Q.map (U.topIso.inv a • 𝟙 L))) ≫
        τ.map (targetOpenModel U I).inv =
    U.topIso.inv a • ((sourceOpenModel U A).hom ≫ E.equiv K L r (e.hom (u.symm x)) ≫
      τ.map (targetOpenModel U I).inv)
  rw [CategoryTheory.Functor.map_id (DerivedCategory.Q (C := U.toScheme.Modules)) K]
  simp only [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_smul,
    Linear.comp_smul, Linear.smul_comp, Category.assoc]
  rw [Category.id_comp (τ.map (targetOpenModel U I).inv),
    Category.id_comp (E.equiv K L r (e.hom (u.symm x)) ≫ τ.map (targetOpenModel U I).inv)]

private def representativeComparisonData (h : flasqueHomType.{u}) (E : ShiftedMorphisms.{u})
    {H : InternalMaps.{u}} {S : SignedModel H} (D : LocalizedModel S) :
    RepresentativeComparison D :=
  ⟨representativeEquiv h E D, representativeEquiv_onCocycle h E D,
    representativeEquiv_naturality h E D⟩

/-- The section-ring linear comparison for the localized bifunctor. -/
def linearComparison (h : flasqueHomType.{u}) (E : ShiftedMorphisms.{u})
    {H : InternalMaps.{u}} {S : SignedModel H} (D : LocalizedModel S) (U : X.Opens)
    (G : DerivedCategory.Bounded X.Modules) (M : DerivedCategory.Plus X.Modules) (r : ℤ) :
    letI := sectionsLinear U.toScheme
    letI := Module.compHom (derivedMorphisms U G M r) U.topIso.inv.hom
    (hypercohomology U r).obj ((D.rHom X).obj (op G, M)) ≃ₗ[Γ(X, U)] derivedMorphisms U G M r := by
  letI := sectionsLinear U.toScheme
  letI := Module.compHom (derivedMorphisms U G M r) U.topIso.inv.hom
  let p := (op G, M)
  let F := representativeQ X
  let q := F.objPreimage p
  let i := F.objObjPreimageIso p
  let e := additiveComparison (representativeComparisonData h E D) U r
  let w := (hypercohomology U r).map ((D.rHom X).map i.inv)
  let v : derivedMorphisms U (F.obj q).1.unop (F.obj q).2 r →+
      derivedMorphisms U G M r := ((morphismsFunctor U r).map i.hom).hom
  let l : (hypercohomology U r).obj ((D.rHom X).obj p) ≃+ derivedMorphisms U G M r :=
    AddEquiv.ulift.symm.trans ((e.app p).addCommGroupIsoToAddEquiv)
  refine { l with map_smul' := fun a x => ?_ }
  change v (representativeEquiv h E D U q.1.unop q.2 r (w (a • x))) =
    U.topIso.inv a • v (representativeEquiv h E D U q.1.unop q.2 r (w x))
  rw [w.hom.map_smul, representativeEquiv_smul h E D U q.1.unop q.2 r]
  let z := representativeEquiv h E D U q.1.unop q.2 r (w x)
  let α := (onOpenDerived U).map (DerivedCategory.Bounded.ι.map i.hom.1.unop)
  let β := (shiftFunctor _ r).map ((onOpenDerived U).map (DerivedCategory.Plus.ι.map i.hom.2))
  change α ≫ (U.topIso.inv a • z) ≫ β = U.topIso.inv a • (α ≫ z ≫ β)
  rw [Linear.smul_comp, Linear.comp_smul]

theorem linearComparison_naturality (h : flasqueHomType.{u}) (E : ShiftedMorphisms.{u})
    {H : InternalMaps.{u}} {S : SignedModel H} (D : LocalizedModel S) (U : X.Opens)
    {G G' : DerivedCategory.Bounded X.Modules} {M M' : DerivedCategory.Plus X.Modules}
    (f : G' ⟶ G) (g : M ⟶ M') (r : ℤ)
    (x : (hypercohomology U r).obj ((D.rHom X).obj (op G, M))) :
    linearComparison h E D U G' M' r ((hypercohomology U r).map ((D.rHom X).map (f.op, g)) x) =
      (onOpenDerived U).map (DerivedCategory.Bounded.ι.map f) ≫ linearComparison h E D U G M r x ≫
        (shiftFunctor _ r).map ((onOpenDerived U).map (DerivedCategory.Plus.ι.map g)) :=
  congr($((additiveComparison (representativeComparisonData h E D) U r).hom.naturality
    (X := (op G, M)) (Y := (op G', M')) (f.op, g)) (ULift.up x))

theorem linearComparison_onCocycle (h : flasqueHomType.{u}) (E : ShiftedMorphisms.{u})
    {H : InternalMaps.{u}} {S : SignedModel H} (D : LocalizedModel S)
    (U : X.Opens) (A : BoundedComplex X) (I : InjectiveComplex X) (r : ℤ)
    (z : Cocycle ((onOpenComplex U).obj A.obj) ((onOpenComplex U).obj I.obj) r) :
    let K := (onOpenComplex U).obj A.obj
    let L := (onOpenComplex U).obj I.obj
    let x := (modelAbelianHomology S U A.obj I.obj r).inv
      ((homologyAddEquiv K L r).symm (CohomologyClass.mk z))
    linearComparison h E D U ((boundedQ X).obj A) ((injectiveQ X).obj I) r
        (modelSectionMap D U A I r x) = cocycleMorphism U A I r z := by
  intro K L x
  change (additiveComparison (representativeComparisonData h E D) U r).hom.app
      (op ((boundedQ X).obj A), (injectiveQ X).obj I) (ULift.up (modelSectionMap D U A I r x)) = _
  rw [additiveComparison_onRepresentatives]
  exact representativeEquiv_onCocycle h E D U A I r z

private def fixedCoefficientIso {H : InternalMaps.{u}} {S : SignedModel H}
    (D : LocalizedModel S) {M N : DerivedCategory.Plus X.Modules} (e : M ≅ N) :
    D.first M ≅ D.first N :=
  NatIso.ofComponents (fun G => (D.rHom X).mapIso ((Iso.refl G).prod e)) (by
    intro G G' f
    change (D.rHom X).map (X := (G, M)) (Y := (G', M)) (f, 𝟙 M) ≫
        (D.rHom X).map (X := (G', M)) (Y := (G', N)) (𝟙 G', e.hom) =
      (D.rHom X).map (X := (G, M)) (Y := (G, N)) (𝟙 G, e.hom) ≫
        (D.rHom X).map (X := (G, N)) (Y := (G', N)) (f, 𝟙 N)
    rw [← (D.rHom X).map_comp, ← (D.rHom X).map_comp]
    congr 1
    apply Prod.hom_ext <;> simp)

private def fixedSourceIso {H : InternalMaps.{u}} {S : SignedModel H}
    (D : LocalizedModel S) {G G' : DerivedCategory.Bounded X.Modules} (e : G ≅ G') :
    D.second G ≅ D.second G' :=
  NatIso.ofComponents (fun M => (D.rHom X).mapIso ((Iso.op e.symm).prod (Iso.refl M))) (by
    intro M N f
    change (D.rHom X).map (X := (op G, M)) (Y := (op G, N)) (𝟙 _, f) ≫
        (D.rHom X).map (X := (op G, N)) (Y := (op G', N)) (e.inv.op, 𝟙 N) =
      (D.rHom X).map (X := (op G, M)) (Y := (op G', M)) (e.inv.op, 𝟙 M) ≫
        (D.rHom X).map (X := (op G', M)) (Y := (op G', N)) (𝟙 _, f)
    rw [← (D.rHom X).map_comp, ← (D.rHom X).map_comp]
    congr 1
    apply Prod.hom_ext <;> simp)

private def normalizedFirst {H : InternalMaps.{u}} {S : SignedModel H}
    {D : LocalizedModel S} {sh : ShiftComparisons S}
    (T : TriangulatedComparisons D sh) (M : DerivedCategory.Plus X.Modules) :
    { c : (D.first M).CommShift ℤ // letI := c; (D.first M).IsTriangulated } := by
  classical
  by_cases h : ∃ I : InjectiveComplex X, (injectiveQ X).obj I = M
  · exact ⟨T.firstShift M, T.firstTriangles M⟩
  · let I := (injectiveQ X).objPreimage M
    let e := fixedCoefficientIso D ((injectiveQ X).objObjPreimageIso M)
    letI := T.firstShift ((injectiveQ X).obj I)
    letI := T.firstTriangles ((injectiveQ X).obj I)
    letI := Functor.CommShift.ofIso e ℤ
    letI := Functor.CommShift.ofIso_compatibility e ℤ
    exact ⟨Functor.CommShift.ofIso e ℤ, Functor.isTriangulated_of_iso e⟩

private def normalizedSecond {H : InternalMaps.{u}} {S : SignedModel H}
    {D : LocalizedModel S} {sh : ShiftComparisons S}
    (T : TriangulatedComparisons D sh) (G : DerivedCategory.Bounded X.Modules) :
    { c : (D.second G).CommShift ℤ // letI := c; (D.second G).IsTriangulated } := by
  classical
  by_cases h : ∃ A : BoundedComplex X, (boundedQ X).obj A = G
  · exact ⟨T.secondShift G, T.secondTriangles G⟩
  · let A := (boundedQ X).objPreimage G
    let e := fixedSourceIso D ((boundedQ X).objObjPreimageIso G)
    letI := T.secondShift ((boundedQ X).obj A)
    letI := T.secondTriangles ((boundedQ X).obj A)
    letI := Functor.CommShift.ofIso e ℤ
    letI := Functor.CommShift.ofIso_compatibility e ℤ
    exact ⟨Functor.CommShift.ofIso e ℤ, Functor.isTriangulated_of_iso e⟩

/-- Choose shifts on derived objects by transport along representative isomorphisms.
The original prescribed shifts are retained on the images of representatives. -/
def normalizeShifts {H : InternalMaps.{u}} {S : SignedModel H}
    {D : LocalizedModel S} {sh : ShiftComparisons S} (T : TriangulatedComparisons D sh) :
    TriangulatedComparisons D sh where
  firstShift M := (normalizedFirst T M).1
  secondShift G := (normalizedSecond T G).1
  firstTriangles M := (normalizedFirst T M).2
  secondTriangles G := (normalizedSecond T G).2
  firstOnRepresentatives := fun A I a => by
    classical
    have h : ∃ J : InjectiveComplex _, (injectiveQ _).obj J = (injectiveQ _).obj I := ⟨I, rfl⟩
    have hs : (normalizedFirst T ((injectiveQ _).obj I)).1 = T.firstShift ((injectiveQ _).obj I) := by
      simp [normalizedFirst, h]
    dsimp only
    rw [hs]
    exact T.firstOnRepresentatives A I a
  secondOnRepresentatives := fun A I a => by
    classical
    have h : ∃ B : BoundedComplex _, (boundedQ _).obj B = (boundedQ _).obj A := ⟨A, rfl⟩
    have hs : (normalizedSecond T ((boundedQ _).obj A)).1 = T.secondShift ((boundedQ _).obj A) := by
      simp [normalizedSecond, h]
    dsimp only
    rw [hs]
    exact T.secondOnRepresentatives A I a

namespace CochainShift

variable {K L : Complex X}

/-- Reindexing the coefficient complex agrees with adding shifts
on the target of the corresponding chain map. -/
theorem rightUnshift_hom (s r : ℤ) (z : Cocycle K (L⟦s⟧) r) :
    Cocycle.equivHomShift.symm (z.rightUnshift (s + r) (add_comm r s)) =
      Cocycle.equivHomShift.symm z ≫ (shiftFunctorAdd (Complex X) s r).inv.app L := by
  apply HomologicalComplex.Hom.ext
  funext p
  simp only [Cocycle.equivHomShift_symm_apply, Cocycle.homOf_f, HomologicalComplex.comp_f,
    CochainComplex.shiftFunctorAdd_inv_app_f, Cocycle.rightShift_coe, Cocycle.rightUnshift_coe,
    Cochain.rightShift, Cochain.rightUnshift, Cochain.mk_v,
    CochainComplex.shiftFunctorObjXIso, HomologicalComplex.XIsoOfEq, eqToIso,
    Category.assoc, eqToHom_trans]

end CochainShift


namespace CochainShift

variable {K L : Complex X}

/-- Reindexing the source complex carries the signed source-shift factor. -/
theorem leftUnshift_hom (s r : ℤ) (z : Cocycle (K⟦-s⟧) L r) :
    Cocycle.equivHomShift.symm (z.leftUnshift (s + r) (by omega)) =
      ((-s) * r + ((-s) * ((-s) - 1) / 2)).negOnePow •
        ((shiftFunctorCompIsoId (Complex X) (-s) s (by omega)).inv.app K ≫
          (shiftFunctor (Complex X) s).map (Cocycle.equivHomShift.symm z) ≫
          (shiftFunctorAdd' (Complex X) r s (s + r) (add_comm r s)).inv.app L) := by
  apply HomologicalComplex.Hom.ext
  funext p
  simp only [shiftFunctorCompIsoId, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app,
    HomologicalComplex.comp_f, CochainComplex.shiftFunctorZero_inv_app_f,
    CochainComplex.shiftFunctorAdd'_hom_app_f', CochainComplex.shiftFunctorAdd'_inv_app_f',
    CochainComplex.shiftFunctor_map_f', HomologicalComplex.units_smul_f_apply,
    Cocycle.equivHomShift_symm_apply, Cocycle.homOf_f, Cocycle.rightShift_coe, Cocycle.leftUnshift_coe]
  rw [Cochain.rightShift_v _ _ _ _ _ _ _ (p + (s + r)) rfl,
    Cochain.rightShift_v _ _ _ _ _ _ _ (p + s + r) rfl,
    Cochain.leftUnshift_v _ _ _ _ _ _ (p + s) (by omega)]
  have hv := Cochain.v_comp_XIsoOfEq_hom (z : Cochain (K⟦-s⟧) L r)
    (p + s) (p + (s + r)) (p + s + r) (by omega) (by omega)
  rw [← hv]
  simp only [CochainComplex.shiftFunctorObjXIso, HomologicalComplex.XIsoOfEq, eqToIso,
    Category.assoc, eqToHom_trans, Linear.units_smul_comp]

/-- The coefficient reindexing commutes with localization and the target shifts. -/
theorem rightUnshift_derived (E : ShiftedMorphisms.{u}) [L.IsKInjective]
    (s r : ℤ) (z : Cocycle K (L⟦s⟧) r) :
    E.equiv K L (s + r) ((homologyAddEquiv K L _).symm
      (CohomologyClass.mk (z.rightUnshift (s + r) (add_comm r s)))) =
      E.equiv K (L⟦s⟧) r ((homologyAddEquiv K (L⟦s⟧) _).symm (CohomologyClass.mk z)) ≫
        (shiftFunctor (DC X) r).map ((DerivedCategory.Q.commShiftIso s).hom.app L) ≫
        (shiftFunctorAdd (DC X) s r).inv.app (DerivedCategory.Q.obj L) := by
  rw [E.onCocycle, E.onCocycle, rightUnshift_hom, CategoryTheory.Functor.map_comp,
    Category.assoc, DerivedCategory.Q.commShiftIso_add s r]
  simp only [Functor.CommShift.isoAdd_hom_app, Category.assoc,
    ← CategoryTheory.Functor.map_comp_assoc, Iso.inv_hom_id_app]
  have hid : Cocycle.equivHomShift.symm z ≫ 𝟙
      ((shiftFunctor (Complex X) s ⋙ shiftFunctor (Complex X) r).obj L) =
      Cocycle.equivHomShift.symm z := Category.comp_id _
  rw [hid]

/-- The source shift sign also governs the comparison in the derived category. -/
theorem leftUnshift_derived (E : ShiftedMorphisms.{u}) [L.IsKInjective]
    (s r : ℤ) (z : Cocycle (K⟦-s⟧) L r) :
    E.equiv K L (s + r) ((homologyAddEquiv K L _).symm
      (CohomologyClass.mk (z.leftUnshift (s + r) (by omega)))) =
      ((-s) * r + ((-s) * ((-s) - 1) / 2)).negOnePow •
        ((shiftFunctorCompIsoId (DC X) (-s) s (by omega)).inv.app (DerivedCategory.Q.obj K) ≫
          (shiftFunctor (DC X) s).map ((DerivedCategory.Q.commShiftIso (-s)).inv.app K ≫
            E.equiv (K⟦-s⟧) L r
              ((homologyAddEquiv (K⟦-s⟧) L _).symm (CohomologyClass.mk z))) ≫
          (shiftFunctorAdd' (DC X) r s (s + r) (add_comm r s)).inv.app (DerivedCategory.Q.obj L)) := by
  let Q := DerivedCategory.Q (C := X.Modules)
  let f := Cocycle.equivHomShift.symm z
  rw [E.onCocycle, E.onCocycle, leftUnshift_hom]
  have hadd :
      Q.map ((shiftFunctorAdd' (Complex X) r s (s + r) (add_comm r s)).inv.app L) ≫
          (Q.commShiftIso (s + r)).hom.app L =
      (Q.commShiftIso s).hom.app (L⟦r⟧) ≫
        (shiftFunctor (DC X) s).map ((Q.commShiftIso r).hom.app L) ≫
        (shiftFunctorAdd' (DC X) r s (s + r) (add_comm r s)).inv.app (Q.obj L) := by
    rw [Q.commShiftIso_add' (add_comm r s)]
    simp only [Functor.CommShift.isoAdd'_hom_app,
      ← CategoryTheory.Functor.map_comp_assoc, Iso.inv_hom_id_app]
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
  simp only [CategoryTheory.Functor.map_units_smul, Linear.units_smul_comp,
    CategoryTheory.Functor.map_comp, Category.assoc, Functor.map_shiftFunctorCompIsoId_inv_app]
  rw [hadd]
  have hn := Q.commShiftIso_inv_naturality f s
  change (shiftFunctor (DC X) s).map (Q.map f) ≫ (Q.commShiftIso s).inv.app (L⟦r⟧) =
    (Q.commShiftIso s).inv.app (K⟦-s⟧) ≫ Q.map ((shiftFunctor (Complex X) s).map f) at hn
  rw [← reassoc_of% hn, Iso.inv_hom_id_app_assoc]

end CochainShift


section RepresentativeShifts

private lemma shiftMap_naturality {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [HasShift C ℤ] [HasShift D ℤ] {F G : C ⥤ D} [F.CommShift ℤ] [G.CommShift ℤ]
    (τ : F ⟶ G) [NatTrans.CommShift τ ℤ] (L : D ⥤ E) [L.ShiftSequence ℤ]
    {a b : C} {s : ℤ} (k : ShiftedHom a b s) (r n : ℤ) (h : s+r=n) :
    L.shiftMap (k.map F) r n h ≫ (L.shift n).map (τ.app b) =
      (L.shift r).map (τ.app a) ≫ L.shiftMap (k.map G) r n h := by
  have hh := ShiftedHom.map_naturality k τ
  rw [ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp] at hh
  rw [← L.shiftMap_comp, hh, L.shiftMap_comp']

private lemma plusShiftMap {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    {a b : DerivedCategory.Plus C} {s : ℤ} (k : ShiftedHom a b s)
    (r n : ℤ) (h : s+r=n) :
    (DerivedCategory.homologyFunctor C 0).shiftMap (k.map DerivedCategory.Plus.ι) r n h =
      (DerivedCategory.Plus.homologyFunctor C 0).shiftMap k r n h := by
  simp [Functor.shiftMap, ShiftedHom.map, DerivedCategory.Plus.homologyFunctor,
    Functor.shiftIso]
  let L := DerivedCategory.homologyFunctor C
  let j := DerivedCategory.Plus.ι (C := C)
  let v := (L r).map ((j.commShiftIso s).hom.app b) ≫ ((L 0).shiftIso s r n h).hom.app b.obj
  change (L r).map k.hom ≫ v = (L r).map k.hom ≫ 𝟙 _ ≫ v
  exact congrArg (fun f => (L r).map k.hom ≫ f) (Category.id_comp v).symm

private lemma plusHomologyShiftMap {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] {a b : CochainComplex.Plus C} {s : ℤ}
    (k : ShiftedHom a b s) (r n : ℤ) (h : s+r=n) :
    (DerivedCategory.Plus.homologyFunctor C 0).shiftMap (k.map DerivedCategory.Plus.Q) r n h =
      let j := DerivedCategory.Plus.QCompιIso C
      let hom := DerivedCategory.homologyFunctor C
      let cmp := DerivedCategory.homologyFunctorFactors C
      (hom r).map (j.hom.app a) ≫ (cmp r).hom.app a.obj ≫
        (HomologicalComplex.homologyFunctor C (.up ℤ) 0).shiftMap
          (k.map (CochainComplex.Plus.ι C)) r n h ≫
        (cmp n).inv.app b.obj ≫ (hom n).map (j.inv.app b) := by
  rw [← plusShiftMap, ← ShiftedHom.comp_map]
  rw [← ShiftedHom.map_naturality_2 k (DerivedCategory.Plus.QCompιIso C)]
  rw [ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀,
    Functor.shiftMap_comp', Functor.shiftMap_comp, ShiftedHom.comp_map,
    DerivedCategory.shiftMap_homologyFunctor_map_Q _ r n h]
  simp only [Category.assoc]
  rfl

private lemma sectionUnitShiftMap (U : X.Opens) {a b : CochainComplex.Plus X.Modules}
    {s : ℤ} (k : ShiftedHom a b s) (r n : ℤ) (h : s+r=n) :
    let F := sections U
    let L := DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} Γ(X,U))
    (L 0).shiftMap ((k.map F.mapCochainComplexPlus).map DerivedCategory.Plus.Q) r n h ≫
      (L n).map (F.rightDerivedFunctorPlusUnit.app b) =
    (L r).map (F.rightDerivedFunctorPlusUnit.app a) ≫
      (L 0).shiftMap ((k.map DerivedCategory.Plus.Q).map F.rightDerivedFunctorPlus) r n h := by
  dsimp only
  rw [← ShiftedHom.comp_map, ← ShiftedHom.comp_map]
  exact shiftMap_naturality (sections U).rightDerivedFunctorPlusUnit
    (DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} Γ(X,U)) 0) k r n h

private def plusModelShift {K L : CochainComplex.Plus X.Modules} {s : ℤ}
    (f : K.obj ⟶ L.obj⟦s⟧) : ShiftedHom K L s :=
  (CochainComplex.Plus.ι X.Modules).preimage
    (f ≫ ((CochainComplex.Plus.ι X.Modules).commShiftIso s).inv.app L)

private lemma plusModelShift_map {K L : CochainComplex.Plus X.Modules} {s : ℤ}
    (f : K.obj ⟶ L.obj⟦s⟧) :
    (plusModelShift f).map (CochainComplex.Plus.ι X.Modules) = f := by
  let j := CochainComplex.Plus.ι X.Modules
  change j.map (j.preimage (f ≫ (j.commShiftIso s).inv.app L)) ≫
    (j.commShiftIso s).hom.app L = f
  rw [Functor.map_preimage, Category.assoc, Iso.inv_hom_id_app]
  exact Category.comp_id f

private lemma modelShift_conjugate {H : InternalMaps.{u}} {S : SignedModel H}
    (D : LocalizedModel S) (A A' : BoundedComplex X) (I I' : InjectiveComplex X)
    (s : ℤ) (f : totalObj S A'.obj I'.obj ⟶ (totalObj S A.obj I.obj)⟦s⟧)
    (k : ShiftedHom
      ((D.rHom X).obj (op ((boundedQ X).obj A'), (injectiveQ X).obj I'))
      ((D.rHom X).obj (op ((boundedQ X).obj A), (injectiveQ X).obj I)) s)
    (hk : k.map DerivedCategory.Plus.ι ≫ (D.realize A I).hom⟦s⟧' =
      (D.realize A' I').hom ≫ ShiftedHom.map f DerivedCategory.Q) :
    k ≫ (((D.model X).app (op A,I)).hom)⟦s⟧' =
      ((D.model X).app (op A',I')).hom ≫ (plusModelShift f).map DerivedCategory.Plus.Q := by
  let C := X.Modules
  let j := DerivedCategory.Plus.ι (C := C)
  let K := (modelPlus S X).obj (op A,I)
  let K' := (modelPlus S X).obj (op A',I')
  let e := DerivedCategory.Plus.QCompιIso C
  let m := (D.model X).app (op A,I)
  let m' := (D.model X).app (op A',I')
  let g := plusModelShift (K := K') (L := K) f
  have h := ShiftedHom.map_naturality g e.hom
  rw [ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp, ShiftedHom.comp_map,
      ShiftedHom.comp_map, plusModelShift_map] at h
  change ((g.map DerivedCategory.Plus.Q).map j) ≫ (e.hom.app K)⟦s⟧' =
    e.hom.app K' ≫ ShiftedHom.map f DerivedCategory.Q at h
  change k.map j ≫ (j.map m.hom ≫ e.hom.app K)⟦s⟧' =
    (j.map m'.hom ≫ e.hom.app K') ≫ ShiftedHom.map f DerivedCategory.Q at hk
  rw [Functor.map_comp, Category.assoc, ← h] at hk
  apply j.map_injective
  rw [Functor.map_comp, Functor.map_comp]
  apply (cancel_mono ((j.commShiftIso s).hom.app (DerivedCategory.Plus.Q.obj K) ≫
    (e.hom.app K)⟦s⟧')).1
  have hn := j.commShiftIso_hom_naturality m.hom s
  change j.map ((shiftFunctor _ s).map m.hom) ≫ (j.commShiftIso s).hom.app
      (DerivedCategory.Plus.Q.obj K) =
    (j.commShiftIso s).hom.app _ ≫ (shiftFunctor _ s).map (j.map m.hom) at hn
  simp only [Category.assoc]
  change j.map k ≫ j.map ((shiftFunctor _ s).map m.hom) ≫
      (j.commShiftIso s).hom.app (DerivedCategory.Plus.Q.obj K) ≫ (e.hom.app K)⟦s⟧' =
    j.map m'.hom ≫ j.map (g.map DerivedCategory.Plus.Q) ≫
      (j.commShiftIso s).hom.app (DerivedCategory.Plus.Q.obj K) ≫ (e.hom.app K)⟦s⟧'
  rw [reassoc_of% hn]
  simp only [ShiftedHom.map, Category.assoc] at hk
  exact hk

private lemma plusModelShift_sections (U : X.Opens)
    {K L : CochainComplex.Plus X.Modules} {s : ℤ}
    (f : K.obj ⟶ L.obj⟦s⟧) :
    (((plusModelShift (K := K) (L := L) f).map (sections U).mapCochainComplexPlus).map
      (CochainComplex.Plus.ι (ModuleCat.{u} Γ(X,U)))) = ShiftedHom.map f (moduleSections U) := by
  let P := (sections U).mapCochainComplexPlus
  let j := CochainComplex.Plus.ι (ModuleCat.{u} Γ(X,U))
  let i := CochainComplex.Plus.ι X.Modules
  let e := (sections U).mapCochainComplexPlusCompι
  let k := plusModelShift (K := K) (L := L) f
  have h := ShiftedHom.map_naturality k e.hom
  rw [ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp, ShiftedHom.comp_map,
    ShiftedHom.comp_map, plusModelShift_map] at h
  change (k.map P).map j ≫ (shiftFunctor _ s).map (𝟙 (j.obj (P.obj L))) =
    𝟙 (j.obj (P.obj K)) ≫ ShiftedHom.map f (moduleSections U) at h
  rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp] at h
  exact h

private def representativeValue {H : InternalMaps.{u}} {S : SignedModel H}
    (D : LocalizedModel S) (A : BoundedComplex X) (I : InjectiveComplex X) :=
  (D.rHom X).obj (op ((boundedQ X).obj A), (injectiveQ X).obj I)

/-- A shifted map of signed representatives computes the map on derived sections. -/
private lemma modelSectionMap_shiftMap {H : InternalMaps.{u}} {S : SignedModel H}
    (D : LocalizedModel S) (U : X.Opens)
    (A A' : BoundedComplex X) (I I' : InjectiveComplex X)
    (s r n : ℤ) (hn : s+r=n)
    (f : totalObj S A'.obj I'.obj ⟶ (totalObj S A.obj I.obj)⟦s⟧)
    (k : ShiftedHom (representativeValue D A' I') (representativeValue D A I) s)
    (hk : k.map DerivedCategory.Plus.ι ≫ (D.realize A I).hom⟦s⟧' =
      (D.realize A' I').hom ≫ ShiftedHom.map f DerivedCategory.Q) :
    modelSectionMap D U A' I' r ≫
      (DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} Γ(X,U)) 0).shiftMap
        (k.map (sections U).rightDerivedFunctorPlus) r n hn =
    (HomologicalComplex.homologyFunctor (ModuleCat.{u} Γ(X,U)) (.up ℤ) 0).shiftMap
        (ShiftedHom.map f (moduleSections U)) r n hn ≫
      modelSectionMap D U A I n := by
  let F := sections U
  let R := ModuleCat.{u} Γ(X,U)
  let L := DerivedCategory.Plus.homologyFunctor R
  let Q := DerivedCategory.Plus.Q (C := X.Modules)
  let P := F.mapCochainComplexPlus
  let V := F.rightDerivedFunctorPlus
  let K := (modelPlus S X).obj (op A,I)
  let K' := (modelPlus S X).obj (op A',I')
  let e := (D.model X).app (op A,I)
  let e' := (D.model X).app (op A',I')
  let g := plusModelShift (K := K') (L := K) f
  have h := modelShift_conjugate D A A' I I' s f k hk
  have he : e'.inv ≫ k = g.map Q ≫ e.inv⟦s⟧' := by
    apply (cancel_mono (e.hom⟦s⟧')).1
    rw [Category.assoc, h, Iso.inv_hom_id_assoc, Category.assoc, ← Functor.map_comp,
      Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id]
  have hv :
      (L r).map (V.map e'.inv) ≫ (L 0).shiftMap (k.map V) r n hn =
      (L 0).shiftMap ((g.map Q).map V) r n hn ≫ (L n).map (V.map e.inv) := by
    change ((L 0).shift r).map (V.map e'.inv) ≫ _ =
      _ ≫ ((L 0).shift n).map (V.map e.inv)
    rw [← (L 0).shiftMap_comp' (V.map e'.inv), ← (L 0).shiftMap_comp]
    congr 1
    change V.map e'.inv ≫ (k.map V) = (g.map Q).map V ≫ (V.map e.inv)⟦s⟧'
    have hnV := V.commShiftIso_hom_naturality e.inv s
    simp only [ShiftedHom.map, Category.assoc, ← V.map_comp_assoc, he]
    simp only [V.map_comp, Category.assoc]
    exact congrArg (fun f => V.map (Q.map g) ≫
      V.map ((Q.commShiftIso s).hom.app K) ≫ f) hnV
  have hU := sectionUnitShiftMap U g r n hn
  have hp := plusHomologyShiftMap (g.map P) r n hn
  change (L 0).shiftMap ((g.map P).map DerivedCategory.Plus.Q) r n hn = _ at hp
  have hP := plusModelShift_sections U (K := K') (L := K) f
  change ((g.map P).map (CochainComplex.Plus.ι R)) = _ at hP
  rw [hP] at hp
  let hF := DerivedCategory.homologyFunctor R
  let c := DerivedCategory.homologyFunctorFactors R
  let j := DerivedCategory.Plus.QCompιIso R
  let T := HomologicalComplex.homologyFunctor R (.up ℤ) 0
  let p := ShiftedHom.map f (moduleSections U)
  change (c r).inv.app (P.obj K').obj ≫
    (hF r).map (j.inv.app (P.obj K')) ≫ (L r).map (F.rightDerivedFunctorPlusUnit.app K') ≫
    (L r).map (V.map e'.inv) ≫ (L 0).shiftMap (k.map V) r n hn =
    T.shiftMap p r n hn ≫ (c n).inv.app (P.obj K).obj ≫
      (hF n).map (j.inv.app (P.obj K)) ≫ (L n).map (F.rightDerivedFunctorPlusUnit.app K) ≫
      (L n).map (V.map e.inv)
  change _ = (hF r).map (j.hom.app (P.obj K')) ≫ (c r).hom.app (P.obj K').obj ≫
      T.shiftMap p r n hn ≫ (c n).inv.app (P.obj K).obj ≫
      (hF n).map (j.inv.app (P.obj K)) at hp
  rw [hv, ← reassoc_of% hU, reassoc_of% hp, ← (hF r).map_comp_assoc, Iso.inv_hom_id_app]
  have hi : (hF r).map (𝟙 ((CochainComplex.Plus.ι R ⋙ DerivedCategory.Q).obj (P.obj K'))) = 𝟙 _ :=
    (hF r).map_id _
  rw [hi]
  let v := (c r).hom.app (P.obj K').obj ≫ T.shiftMap p r n hn ≫
    (c n).inv.app (P.obj K).obj ≫ (hF n).map (j.inv.app (P.obj K)) ≫
    (L n).map (F.rightDerivedFunctorPlusUnit.app K) ≫ (L n).map (V.map e.inv)
  change (c r).inv.app (P.obj K').obj ≫ 𝟙 _ ≫ v = _
  rw [Category.id_comp v, Iso.inv_hom_id_app_assoc]


private lemma shiftedConjugate_of_iso {H : InternalMaps.{u}} {S : SignedModel H}
    (D : LocalizedModel S) (A A' : BoundedComplex X) (I I' : InjectiveComplex X)
    (s : ℤ) (sh : (totalObj S A.obj I.obj)⟦s⟧ ≅ totalObj S A'.obj I'.obj)
    (b : (representativeValue D A I)⟦s⟧ ≅ representativeValue D A' I')
    (hb : DerivedCategory.Plus.ι.mapIso b ≪≫ D.realize A' I' =
      (DerivedCategory.Plus.ι.commShiftIso s).app (representativeValue D A I) ≪≫
        (shiftFunctor (DC X) s).mapIso (D.realize A I) ≪≫
        ((DerivedCategory.Q.commShiftIso s).app (totalObj S A.obj I.obj)).symm ≪≫
        DerivedCategory.Q.mapIso sh) :
    ShiftedHom.map b.inv DerivedCategory.Plus.ι ≫ (D.realize A I).hom⟦s⟧' =
      (D.realize A' I').hom ≫ ShiftedHom.map sh.inv DerivedCategory.Q := by
  let j := DerivedCategory.Plus.ι (C := X.Modules)
  let Q := DerivedCategory.Q (C := X.Modules)
  let K := totalObj S A.obj I.obj
  let e := (Q.commShiftIso s).app K
  let c := (j.commShiftIso s).app (representativeValue D A I)
  let q := (shiftFunctor (DC X) s).map (D.realize A I).hom
  have h := congrArg Iso.hom hb
  change j.map b.hom ≫ (D.realize A' I').hom =
    c.hom ≫ q ≫ e.inv ≫ Q.map sh.hom at h
  change (j.map b.inv ≫ c.hom) ≫ q =
    (D.realize A' I').hom ≫ Q.map sh.inv ≫ e.hom
  apply (cancel_epi (j.map b.hom)).1
  simp only [Category.assoc]
  rw [← j.map_comp_assoc, Iso.hom_inv_id, j.map_id, Category.id_comp, reassoc_of% h,
    ← Q.map_comp_assoc, Iso.hom_inv_id, Q.map_id, Category.id_comp, e.inv_hom_id]
  exact congrArg (fun f => c.hom ≫ f) (Category.comp_id q).symm

private abbrev representativeCoefficientShift (I : InjectiveComplex X) (s : ℤ) :=
  Specs.SchemeFoundations.DerivedSheafHomLocalizedModels.injectiveQShiftIso I s

private def representativeRightShift {H : InternalMaps.{u}} {S : SignedModel H}
    {D : LocalizedModel S} {sh : ShiftComparisons S} (T : TriangulatedComparisons D sh)
    (A : BoundedComplex X) (I : InjectiveComplex X) (s : ℤ) :
    (representativeValue D A I)⟦s⟧ ≅ representativeValue D A (injectiveShift I s) := by
  letI := T.secondShift ((boundedQ X).obj A)
  let F := D.second ((boundedQ X).obj A)
  exact (F.commShiftIso s).symm.app ((injectiveQ X).obj I) ≪≫
    F.mapIso (representativeCoefficientShift I s).symm

private lemma representativeRightShift_conjugate {H : InternalMaps.{u}} {S : SignedModel H}
    {D : LocalizedModel S} {sh : ShiftComparisons S} (T : TriangulatedComparisons D sh)
    (A : BoundedComplex X) (I : InjectiveComplex X) (s : ℤ) :
    (ShiftedHom.map (representativeRightShift T A I s).inv DerivedCategory.Plus.ι) ≫
      (D.realize A I).hom⟦s⟧' =
      (D.realize A (injectiveShift I s)).hom ≫
        ShiftedHom.map (sh.right A.obj I.obj s).inv DerivedCategory.Q :=
  shiftedConjugate_of_iso D A A I (injectiveShift I s) s (sh.right A.obj I.obj s)
    (representativeRightShift T A I s) (T.secondOnRepresentatives A I s)

private def representativeSourceShift (A : BoundedComplex X) (s : ℤ) :
    (boundedQ X).obj (boundedShift A s) ≅ ((boundedQ X).obj A)⟦s⟧ :=
  DerivedCategory.Bounded.ι.preimageIso
    ((DerivedCategory.Q.commShiftIso s).app A.obj ≪≫
      ((DerivedCategory.Bounded.ι.commShiftIso s).app ((boundedQ X).obj A)).symm)

private def representativeLeftShift {H : InternalMaps.{u}} {S : SignedModel H}
    {D : LocalizedModel S} {sh : ShiftComparisons S} (T : TriangulatedComparisons D sh)
    (A : BoundedComplex X) (I : InjectiveComplex X) (s : ℤ) :
    (representativeValue D A I)⟦-s⟧ ≅ representativeValue D (boundedShift A s) I := by
  letI := T.firstShift ((injectiveQ X).obj I)
  let F := D.first ((injectiveQ X).obj I)
  let e := (shiftFunctorOpIso _ (-s) s (by omega)).app (op ((boundedQ X).obj A))
  exact (F.commShiftIso (-s)).symm.app (op ((boundedQ X).obj A)) ≪≫
    F.mapIso (e ≪≫ Iso.op (representativeSourceShift A s))

private lemma representativeLeftShift_conjugate {H : InternalMaps.{u}} {S : SignedModel H}
    {D : LocalizedModel S} {sh : ShiftComparisons S} (T : TriangulatedComparisons D sh)
    (A : BoundedComplex X) (I : InjectiveComplex X) (s : ℤ) :
    (ShiftedHom.map (representativeLeftShift T A I s).inv DerivedCategory.Plus.ι) ≫
      (D.realize A I).hom⟦-s⟧' =
      (D.realize (boundedShift A s) I).hom ≫
        ShiftedHom.map (sh.left A.obj I.obj s).inv DerivedCategory.Q :=
  shiftedConjugate_of_iso D A (boundedShift A s) I I (-s) (sh.left A.obj I.obj s)
    (representativeLeftShift T A I s) (T.firstOnRepresentatives A I s)


private lemma homologyMap_mk {K L K' L' : Complex X} {r n : ℤ}
    (f : (CochainComplex.HomComplex K L).sc r ⟶ (CochainComplex.HomComplex K' L').sc n)
    (x : Cocycle K L r) (y : Cocycle K' L' n)
    (hy : f.τ₂ x.1 = y.1) :
    ShortComplex.homologyMap f ((homologyAddEquiv K L r).symm (CohomologyClass.mk x)) =
      (homologyAddEquiv K' L' n).symm (CohomologyClass.mk y) := by
  let d := leftHomologyData K L r
  let e := leftHomologyData K' L' n
  let S := (CochainComplex.HomComplex K L).sc r
  let T := (CochainComplex.HomComplex K' L').sc n
  have hc : ShortComplex.cyclesMap f (d.cyclesIso.inv x) = e.cyclesIso.inv y := by
    apply (AddCommGrpCat.mono_iff_injective T.iCycles).1 inferInstance
    have hi := ShortComplex.cyclesMap_i f
    have hd := d.cyclesIso_inv_comp_iCycles
    have he := e.cyclesIso_inv_comp_iCycles
    change (ShortComplex.cyclesMap f ≫ T.iCycles) (d.cyclesIso.inv x) =
      (e.cyclesIso.inv ≫ T.iCycles) y
    rw [hi, he]
    exact (congrArg (fun g => f.τ₂ (g x)) hd).trans hy
  have hπ := ShortComplex.homologyπ_naturality f
  change ShortComplex.homologyMap f ((d.π ≫ d.homologyIso.inv) x) =
    (e.π ≫ e.homologyIso.inv) y
  rw [d.π_comp_homologyIso_inv, e.π_comp_homologyIso_inv]
  exact (congrArg (fun f => f (d.cyclesIso.inv x)) hπ).trans
    (congrArg (fun x => T.homologyπ x) hc)

private def shiftShortMap {C : Type*} [Category* C] [Preadditive C]
    {K L : CochainComplex C ℤ} {s : ℤ} (f : K ⟶ L⟦s⟧) (r n : ℤ) (h : s+r=n) :
    K.sc r ⟶ L.sc n :=
  (HomologicalComplex.shortComplexFunctor C (.up ℤ) r).map f ≫
    (CochainComplex.shiftShortComplexFunctorIso C s r n h).hom.app L

private lemma shiftMap_eq_homologyMap {C : Type*} [Category* C] [Abelian C]
    {K L : CochainComplex C ℤ} {s : ℤ} (f : K ⟶ L⟦s⟧) (r n : ℤ) (h : s+r=n) :
    (HomologicalComplex.homologyFunctor C (.up ℤ) 0).shiftMap f r n h =
      ShortComplex.homologyMap (shiftShortMap f r n h) := by
  rw [Functor.shiftMap]
  change HomologicalComplex.homologyMap f r ≫
    (CochainComplex.ShiftSequence.shiftIso C s r n h).hom.app L = _
  rw [CochainComplex.ShiftSequence.shiftIso_hom_app, shiftShortMap, ShortComplex.homologyMap_comp]
  rfl

private def sectionShortMap {H : InternalMaps.{u}} {S : SignedModel H}
    (U : X.Opens) {A B A' B' : Complex X} {r n : ℤ}
    (f : ((moduleSections U).obj (totalObj S A' B')).sc r ⟶
      ((moduleSections U).obj (totalObj S A B)).sc n) :
    (CochainComplex.HomComplex ((onOpenComplex U).obj A') ((onOpenComplex U).obj B')).sc r ⟶
      (CochainComplex.HomComplex ((onOpenComplex U).obj A) ((onOpenComplex U).obj B)).sc n :=
  let C := forget₂ (ModuleCat.{u} Γ(X,U)) AddCommGrpCat.{u}
  let sc := HomologicalComplex.shortComplexFunctor AddCommGrpCat.{u} (.up ℤ)
  (sc r).map (S.sectionIso U A' B').inv ≫ C.mapShortComplex.map f ≫
    (sc n).map (S.sectionIso U A B).hom

private lemma modelAbelianHomology_shortMap {H : InternalMaps.{u}} {S : SignedModel H}
    (U : X.Opens) {A B A' B' : Complex X} {r n : ℤ}
    (f : ((moduleSections U).obj (totalObj S A' B')).sc r ⟶
      ((moduleSections U).obj (totalObj S A B)).sc n) :
    (forget₂ (ModuleCat.{u} Γ(X,U)) AddCommGrpCat.{u}).map (ShortComplex.homologyMap f) ≫
      (modelAbelianHomology S U A B n).hom =
    (modelAbelianHomology S U A' B' r).hom ≫
      ShortComplex.homologyMap (sectionShortMap U f) := by
  simp only [modelAbelianHomology, sectionShortMap, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, ShortComplex.homologyMap_comp, Category.assoc]
  let F := forget₂ (ModuleCat.{u} Γ(X,U)) AddCommGrpCat.{u}
  have hn := ShortComplex.mapHomologyIso_inv_naturality_assoc f F
    ((HomologicalComplex.homologyFunctor AddCommGrpCat.{u} (.up ℤ) n).map (S.sectionIso U A B).hom)
  rw [hn]
  congr 1
  let sc := HomologicalComplex.shortComplexFunctor AddCommGrpCat.{u} (.up ℤ) r
  let e := S.sectionIso U A' B'
  change _ = (HomologicalComplex.homologyFunctor _ (.up ℤ) r).map e.hom ≫
    ShortComplex.homologyMap (sc.map e.inv) ≫ _
  change _ = ShortComplex.homologyMap (sc.map e.hom) ≫
    ShortComplex.homologyMap (sc.map e.inv) ≫ _
  rw [← reassoc_of% (ShortComplex.homologyMap_comp (sc.map e.hom) (sc.map e.inv)), ← sc.map_comp,
    Iso.hom_inv_id, sc.map_id, ShortComplex.homologyMap_id, Category.id_comp]
  rfl

/-- A shift map whose middle component sends the prescribed cocycle to another
prescribed cocycle acts by the corresponding map of classes. -/
private lemma modelAbelianHomology_shiftCocycle {H : InternalMaps.{u}} {S : SignedModel H}
    (U : X.Opens) {A B A' B' : Complex X} {s r n : ℤ} (hn : s+r=n)
    (f : (moduleSections U).obj (totalObj S A' B') ⟶
      ((moduleSections U).obj (totalObj S A B))⟦s⟧)
    (x : Cocycle ((onOpenComplex U).obj A') ((onOpenComplex U).obj B') r)
    (y : Cocycle ((onOpenComplex U).obj A) ((onOpenComplex U).obj B) n)
    (hy : (sectionShortMap U (shiftShortMap f r n hn)).τ₂ x.1 = y.1) :
    let F := HomologicalComplex.homologyFunctor (ModuleCat.{u} Γ(X,U)) (.up ℤ) 0
    let a := (modelAbelianHomology S U A' B' r).inv
      ((homologyAddEquiv _ _ r).symm (CohomologyClass.mk x))
    let b := (modelAbelianHomology S U A B n).inv
      ((homologyAddEquiv _ _ n).symm (CohomologyClass.mk y))
    (F.shiftMap f r n hn) a = b := by
  dsimp only
  rw [shiftMap_eq_homologyMap]
  let e := modelAbelianHomology S U A' B' r
  let e' := modelAbelianHomology S U A B n
  let j := shiftShortMap f r n hn
  let a := (homologyAddEquiv _ _ r).symm (CohomologyClass.mk x)
  let b := (homologyAddEquiv _ _ n).symm (CohomologyClass.mk y)
  change ShortComplex.homologyMap j (e.inv a) = e'.inv b
  apply e'.addCommGroupIsoToAddEquiv.injective
  have h := congrArg (fun f => f (e.inv a)) (modelAbelianHomology_shortMap U j)
  change e'.hom (ShortComplex.homologyMap j (e.inv a)) =
    ShortComplex.homologyMap (sectionShortMap U j) (e.hom (e.inv a)) at h
  rw [show e.hom (e.inv a) = a from e.addCommGroupIsoToAddEquiv.apply_symm_apply a] at h
  exact h.trans ((homologyMap_mk (sectionShortMap U j) x y hy).trans
    (e'.addCommGroupIsoToAddEquiv.apply_symm_apply b).symm)

/-- On the middle degree of a shifted short complex, the shift just reindexes. -/
private lemma shiftShortMap_τ₂ {C : Type*} [Category* C] [Preadditive C]
    {K L : CochainComplex C ℤ} {s : ℤ} (f : K ⟶ L⟦s⟧) (r : ℤ) :
    (shiftShortMap f r (r+s) (add_comm s r)).τ₂ = f.f r := by
  simp [shiftShortMap, CochainComplex.shiftShortComplexFunctorIso_hom_app_τ₂]

private lemma mapComplex_shiftMap_f {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] (F : C ⥤ D) [F.Additive]
    {K L : CochainComplex C ℤ} {s : ℤ} (f : ShiftedHom K L s) (r : ℤ) :
    (f.map (F.mapHomologicalComplex (.up ℤ))).f r = F.map (f.f r) := by
  simp [ShiftedHom.map, Functor.mapHomologicalComplex_commShiftIso_eq]

private lemma sectionShortMap_shift_apply {H : InternalMaps.{u}} {S : SignedModel H}
    (U : X.Opens) {A B A' B' : Complex X} {s : ℤ} (r : ℤ)
    (f : ShiftedHom (totalObj S A' B') (totalObj S A B) s)
    (z : Cochain ((onOpenComplex U).obj A') ((onOpenComplex U).obj B') r) :
    (sectionShortMap U (shiftShortMap (f.map (moduleSections U)) r (r+s) (add_comm s r))).τ₂ z =
      (S.sectionIso U A B).hom.f (r+s)
        ((f.f r).app U ((S.sectionIso U A' B').inv.f r z)) := by
  rw [sectionShortMap]
  change (S.sectionIso U A B).hom.f (r+s)
    ((shiftShortMap (f.map (moduleSections U)) r (r+s) (add_comm s r)).τ₂
      ((S.sectionIso U A' B').inv.f r z)) = _
  rw [shiftShortMap_τ₂, mapComplex_shiftMap_f]
  rfl


open SchemeFoundations.LineBundleSpecs (HomOn homToSheaf)
open private homOn_ext from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
private lemma internalMap_id (H : InternalMaps.{u}) (A B : X.Modules) :
    H.map (𝟙 A) (𝟙 B) = 𝟙 (internalHom A B) := by
  ext U x
  let F := PresheafOfModules.evaluation X.ringCatSheaf.obj (op U)
  haveI : IsIso (homToSheaf A B) := SchemeFoundations.LineBundles.homSections X A B
  let e := F.mapIso (asIso (homToSheaf A B))
  obtain ⟨v, rfl⟩ := e.toLinearEquiv.surjective x
  obtain ⟨w, hw, hw'⟩ := H.app (𝟙 A) (𝟙 B) U v
  have h : w = v := homOn_ext (by
    intro V y
    simpa only [Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] using hw' V y)
  change (H.map (𝟙 A) (𝟙 B)).app U ((homToSheaf A B).app (op U) v) = _
  rw [hw, h]
  rfl

private lemma homToSheaf_app_injective (A B : X.Modules) (U : X.Opens) :
    Function.Injective (fun v : HomOn A B U => (homToSheaf A B).app (op U) v) := by
  haveI : IsIso (homToSheaf A B) := SchemeFoundations.LineBundles.homSections X A B
  exact ((PresheafOfModules.evaluation X.ringCatSheaf.obj (op U)).mapIso
    (asIso (homToSheaf A B))).toLinearEquiv.injective

private lemma rightSectionShift {H : InternalMaps.{u}} {S : SignedModel H}
    (sh : ShiftComparisons S) (U : X.Opens) (A B : Complex X) (s r : ℤ)
    (x : Γ((totalObj S A B).X (r+s), U)) (t : Triplet r) :
    let y := ((sh.right A B s).hom.f r).app U x
    let w : Cochain ((onOpenComplex U).obj A) ((onOpenComplex U).obj (B⟦s⟧)) r :=
      (S.sectionIso U A (B⟦s⟧)).hom.f r y
    let z : Cochain ((onOpenComplex U).obj A) ((onOpenComplex U).obj B) (r+s) :=
      (S.sectionIso U A B).hom.f (r+s) x
    w.v t.p t.q t.hpq = z.v t.p (t.q+s) (by have := t.hpq; omega) := by
  let A' : X.Modules := A.X t.p
  let B' : X.Modules := B.X (t.q+s)
  let t' : Triplet (r+s) := ⟨t.p, t.q+s, by have := t.hpq; omega⟩
  let y := ((sh.right A B s).hom.f r).app U x
  obtain ⟨v, hv, hv'⟩ := S.section_component U A B (r+s) t' x
  obtain ⟨w, hw, hw'⟩ := S.section_component U A (B⟦s⟧) r t y
  have hp := sh.right_component A B s r t
  simp only [CochainComplex.shiftFunctorObjXIso, HomologicalComplex.XIsoOfEq_rfl,
    Iso.refl_hom, Iso.refl_inv, internalMap_id H, Category.comp_id] at hp
  have hproj : (S.π A (B⟦s⟧) t).app U y = (S.π A B t').app U x :=
    (congrArg (fun f => f.app U x) hp).trans (by
      have e : 𝟙 ((totalObj S A B).X (r+s)) ≫ S.π A B t' = S.π A B t' := Category.id_comp _
      exact congrArg (fun f => f.app U x) e)
  have hEq : (show HomOn A' B' U from w) = v := homToSheaf_app_injective A' B' U
    (hw.symm.trans (hproj.trans hv))
  dsimp only
  ext V m
  refine (hw' V m).trans (_root_.Eq.trans ?_ (hv' V m).symm)
  let j : Over U := Over.mk (homOfLE (U.ι_image_le V))
  exact congrArg (fun a : HomOn A' B' U =>
    (B'.restrictAppIso U.ι V).inv (a.val.apply j ((A'.restrictAppIso U.ι V).hom m))) hEq

private def localMapEvaluation {A B : X.Modules} {U : X.Opens} (V : Over U)
    (x : Γ(A, V.left)) : HomOn A B U →+ Γ(B, V.left) where
  toFun f := f.val.apply V x
  map_zero' := rfl
  map_add' := fun _ _ => rfl

private lemma app_zsmul' {M N : X.Modules} (f : M ⟶ N) (U : X.Opens)
    (c : ℤ) (x : Γ(M, U)) : (c • f).app U x = c • f.app U x := by
  let E := SheafOfModules.evaluation X.ringCatSheaf (op U)
  change (E.map (c • f)) x = _
  rw [E.map_zsmul]
  rfl

private lemma leftSectionShift {H : InternalMaps.{u}} {S : SignedModel H}
    (sh : ShiftComparisons S) (U : X.Opens) (A B : Complex X) (s r : ℤ)
    (x : Γ((totalObj S A B).X (r + -s), U)) (t : Triplet r) :
    let y := ((sh.left A B s).hom.f r).app U x
    let w : Cochain ((onOpenComplex U).obj (A⟦s⟧)) ((onOpenComplex U).obj B) r :=
      (S.sectionIso U (A⟦s⟧) B).hom.f r y
    let z : Cochain ((onOpenComplex U).obj A) ((onOpenComplex U).obj B) (r + -s) :=
      (S.sectionIso U A B).hom.f (r + -s) x
    w.v t.p t.q t.hpq =
      (s * r + (s * (s - 1)) / 2).negOnePow • z.v (t.p+s) t.q (by have := t.hpq; omega) := by
  let A' : X.Modules := A.X (t.p+s)
  let B' : X.Modules := B.X t.q
  let t' : Triplet (r + -s) := ⟨t.p+s, t.q, by have := t.hpq; omega⟩
  let y := ((sh.left A B s).hom.f r).app U x
  let ε : ℤˣ := (s * r + (s * (s - 1)) / 2).negOnePow
  obtain ⟨v, hv, hv'⟩ := S.section_component U A B (r + -s) t' x
  obtain ⟨w, hw, hw'⟩ := S.section_component U (A⟦s⟧) B r t y
  have hp := sh.left_component A B s r t
  simp only [CochainComplex.shiftFunctorObjXIso, HomologicalComplex.XIsoOfEq_rfl,
    Iso.refl_hom, internalMap_id H, Category.comp_id] at hp
  have hproj : (S.π (A⟦s⟧) B t).app U y = (ε : ℤ) • (S.π A B t').app U x := by
    refine (congrArg (fun f => f.app U x) hp).trans ?_
    let p := S.π A B t'
    have eq : 𝟙 ((totalObj S A B).X (r + -s)) ≫ p = p := Category.id_comp _
    change (((ε : ℤ) • (𝟙 _ ≫ p)) : (totalObj S A B).X (r + -s) ⟶ _).app U x = _
    rw [eq, app_zsmul']
  have hEq : (show HomOn A' B' U from w) = (ε : ℤ) • v := homToSheaf_app_injective A' B' U (by
    change (homToSheaf A' B').app (op U) w = (homToSheaf A' B').app (op U) ((ε : ℤ) • v)
    rw [_root_.map_zsmul]
    exact hw.symm.trans (hproj.trans (congrArg (fun z : Γ(internalHom A' B', U) =>
      (ε : ℤ) • z) hv)))
  dsimp only
  ext V m
  let f : (onOpen U).obj A' ⟶ (onOpen U).obj B' :=
    ((S.sectionIso U A B).hom.f (r + -s) x).v t'.p t'.q t'.hpq
  change _ = ((ε : ℤ) • f).app V m
  rw [app_zsmul' f V, hw' V m]
  have hf := hv' V m
  change f.app V m = _ at hf
  rw [hf]
  let j : Over U := Over.mk (homOfLE (U.ι_image_le V))
  let ev := localMapEvaluation (A := A') (B := B') j ((A'.restrictAppIso U.ι V).hom m)
  change (B'.restrictAppIso U.ι V).inv (ev w) =
    (ε : ℤ) • (B'.restrictAppIso U.ι V).inv (ev v)
  rw [hEq, _root_.map_zsmul, _root_.map_zsmul]


private lemma rightSectionShortMap {H : InternalMaps.{u}} {S : SignedModel H}
    (sh : ShiftComparisons S) (U : X.Opens) (A B : Complex X) (s r n : ℤ) (hn : s+r=n)
    (z : Cocycle ((onOpenComplex U).obj A) ((onOpenComplex U).obj (B⟦s⟧)) r) :
    let g := ShiftedHom.map (sh.right A B s).inv (moduleSections U)
    let o := ((onOpenComplex U).commShiftIso s).app B
    (sectionShortMap U (shiftShortMap g r n hn)).τ₂ z.1 =
      ((z.postcomp o.hom).rightUnshift n (by omega)).1 := by
  obtain rfl : n = r+s := by omega
  dsimp only
  refine (sectionShortMap_shift_apply U (A := A) (B := B) (A' := A) (B' := B⟦s⟧)
    r (sh.right A B s).inv z.1).trans ?_
  let a := (S.sectionIso U A (B⟦s⟧)).inv.f r z.1
  let x : Γ((totalObj S A B).X (r+s), U) := ((sh.right A B s).inv.f r).app U a
  let w : Cochain ((onOpenComplex U).obj A) ((onOpenComplex U).obj B) (r+s) :=
    (S.sectionIso U A B).hom.f (r+s) x
  let o := ((onOpenComplex U).commShiftIso s).app B
  change w = ((z.postcomp o.hom).rightUnshift (r+s) rfl).1
  rw [Cocycle.rightUnshift_coe]
  have hz : ((z.postcomp o.hom).1 : Cochain _ _ r) = w.rightShift s r rfl := by
    apply Cochain.ext
    intro p q hpq
    let t : Triplet r := ⟨p, q, hpq⟩
    have h := rightSectionShift sh U A B s r x t
    change ((S.sectionIso U A (B⟦s⟧)).hom.f r
      (((sh.right A B s).hom.f r).app U x)).v p q hpq =
      w.v p (q+s) _ at h
    have hx : ((sh.right A B s).hom.f r).app U x = a := by
      have h := congrArg (fun f => (f.f r).app U a) (sh.right A B s).inv_hom_id
      exact h
    have ha : (S.sectionIso U A (B⟦s⟧)).hom.f r a = z.1 :=
      congrArg (fun f => f.f r z.1) (S.sectionIso U A (B⟦s⟧)).inv_hom_id
    rw [hx, ha] at h
    change ((z.1.comp (Cochain.ofHom o.hom) (add_zero r)).v p q hpq) = _
    rw [Cochain.comp_zero_cochain_v, Cochain.ofHom_v, Cochain.rightShift_v _ _ _ _ _ _ _ (q+s)
      (by omega)]
    have ho : o.hom.f q = 𝟙 _ := rfl
    rw [ho]
    refine (Category.comp_id _).trans (h.trans ?_)
    exact (Category.comp_id _).symm
  rw [hz, Cochain.rightUnshift_rightShift]

private lemma leftSectionShortMap {H : InternalMaps.{u}} {S : SignedModel H}
    (sh : ShiftComparisons S) (U : X.Opens) (A B : Complex X) (s r n : ℤ) (hn : -s+r=n)
    (z : Cocycle ((onOpenComplex U).obj (A⟦s⟧)) ((onOpenComplex U).obj B) r) :
    let g := ShiftedHom.map (sh.left A B s).inv (moduleSections U)
    let o := ((onOpenComplex U).commShiftIso s).app A
    (sectionShortMap U (shiftShortMap g r n hn)).τ₂ z.1 =
      ((z.precomp o.inv).leftUnshift n (by omega)).1 := by
  obtain rfl : n = r + -s := by omega
  dsimp only
  refine (sectionShortMap_shift_apply U (A := A) (B := B) (A' := A⟦s⟧) (B' := B)
    r (sh.left A B s).inv z.1).trans ?_
  let a := (S.sectionIso U (A⟦s⟧) B).inv.f r z.1
  let x : Γ((totalObj S A B).X (r + -s), U) := ((sh.left A B s).inv.f r).app U a
  let w : Cochain ((onOpenComplex U).obj A) ((onOpenComplex U).obj B) (r + -s) :=
    (S.sectionIso U A B).hom.f (r + -s) x
  let o := ((onOpenComplex U).commShiftIso s).app A
  change w = ((z.precomp o.inv).leftUnshift (r + -s) (by omega)).1
  rw [Cocycle.leftUnshift_coe]
  have hz : ((z.precomp o.inv).1 : Cochain _ _ r) = w.leftShift s r (by omega) := by
    apply Cochain.ext
    intro p q hpq
    let t : Triplet r := ⟨p, q, hpq⟩
    have h := leftSectionShift sh U A B s r x t
    change ((S.sectionIso U (A⟦s⟧) B).hom.f r
      (((sh.left A B s).hom.f r).app U x)).v p q hpq =
      (s * r + (s * (s - 1)) / 2).negOnePow • w.v (p+s) q _ at h
    have hx : ((sh.left A B s).hom.f r).app U x = a := by
      have h := congrArg (fun f => (f.f r).app U a) (sh.left A B s).inv_hom_id
      exact h
    have ha : (S.sectionIso U (A⟦s⟧) B).hom.f r a = z.1 :=
      congrArg (fun f => f.f r z.1) (S.sectionIso U (A⟦s⟧) B).inv_hom_id
    rw [hx, ha] at h
    change (((Cochain.ofHom o.inv).comp z.1 (zero_add r)).v p q hpq) = _
    rw [Cochain.zero_cochain_comp_v, Cochain.ofHom_v, Cochain.leftShift_v _ _ _ _ _ _ _
      (p+s) (by omega)]
    have ho : o.inv.f p = 𝟙 _ := rfl
    rw [ho, Category.id_comp]
    change _ = (s * r + (s * (s - 1)) / 2).negOnePow •
      (((onOpenComplex U).obj A).shiftFunctorObjXIso s p (p+s) rfl).hom ≫ w.v (p+s) q _
    simp only [CochainComplex.shiftFunctorObjXIso, HomologicalComplex.XIsoOfEq_rfl,
      Iso.refl_hom]
    exact h
  rw [hz, Cochain.leftUnshift_leftShift]


private def representativeCocycleClass {H : InternalMaps.{u}} {S : SignedModel H}
    (D : LocalizedModel S) (U : X.Opens) (A : BoundedComplex X) (I : InjectiveComplex X)
    (r : ℤ) (z : Cocycle ((onOpenComplex U).obj A.obj) ((onOpenComplex U).obj I.obj) r) :
    (hypercohomology U r).obj (representativeValue D A I) :=
  modelSectionMap D U A I r ((modelAbelianHomology S U A.obj I.obj r).inv
    ((homologyAddEquiv _ _ r).symm (CohomologyClass.mk z)))

private lemma representativeCocycleClass_surjective (h : flasqueHomType.{u})
    {H : InternalMaps.{u}} {S : SignedModel H}
    (D : LocalizedModel S) (U : X.Opens) (A : BoundedComplex X) (I : InjectiveComplex X)
    (r : ℤ) : Function.Surjective (representativeCocycleClass D U A I r) := by
  letI := modelSectionMap_isIso h D U A I r
  intro z
  obtain ⟨a, ha⟩ := (asIso (modelSectionMap D U A I r)).toLinearEquiv.surjective z
  obtain ⟨b, hb⟩ := (modelAbelianHomology S U A.obj I.obj r).addCommGroupIsoToAddEquiv.symm.surjective a
  obtain ⟨c, hc⟩ := (homologyAddEquiv _ _ r).symm.surjective b
  obtain ⟨d, rfl⟩ := CohomologyClass.mk_surjective c
  exact ⟨d, (congrArg (fun b => modelSectionMap D U A I r
    ((modelAbelianHomology S U A.obj I.obj r).inv b)) hc).trans
    ((congrArg (fun a => modelSectionMap D U A I r a) hb).trans ha)⟩

private lemma representativeCocycleClass_shift {H : InternalMaps.{u}} {S : SignedModel H}
    (D : LocalizedModel S) (U : X.Opens)
    (A A' : BoundedComplex X) (I I' : InjectiveComplex X)
    (s r n : ℤ) (hn : s+r=n)
    (f : totalObj S A'.obj I'.obj ⟶ (totalObj S A.obj I.obj)⟦s⟧)
    (k : ShiftedHom (representativeValue D A' I') (representativeValue D A I) s)
    (hk : k.map DerivedCategory.Plus.ι ≫ (D.realize A I).hom⟦s⟧' =
      (D.realize A' I').hom ≫ ShiftedHom.map f DerivedCategory.Q)
    (x : Cocycle ((onOpenComplex U).obj A'.obj) ((onOpenComplex U).obj I'.obj) r)
    (y : Cocycle ((onOpenComplex U).obj A.obj) ((onOpenComplex U).obj I.obj) n)
    (hy : (sectionShortMap U (shiftShortMap (ShiftedHom.map f (moduleSections U)) r n hn)).τ₂ x.1 =
      y.1) :
    (DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} Γ(X,U)) 0).shiftMap
        (k.map (sections U).rightDerivedFunctorPlus) r n hn
        (representativeCocycleClass D U A' I' r x) =
      representativeCocycleClass D U A I n y := by
  let a := (modelAbelianHomology S U A'.obj I'.obj r).inv
      ((homologyAddEquiv _ _ r).symm (CohomologyClass.mk x))
  have h := congrArg (fun q => q a) (modelSectionMap_shiftMap D U A A' I I' s r n hn f k hk)
  exact h.trans (congrArg (fun b => modelSectionMap D U A I n b)
    (modelAbelianHomology_shiftCocycle U hn (ShiftedHom.map f (moduleSections U)) x y hy))

private lemma representativeRightShift_class {H : InternalMaps.{u}} {S : SignedModel H}
    {D : LocalizedModel S} {sh : ShiftComparisons S} (T : TriangulatedComparisons D sh)
    (U : X.Opens) (A : BoundedComplex X) (I : InjectiveComplex X) (s r : ℤ)
    (z : Cocycle ((onOpenComplex U).obj A.obj)
      ((onOpenComplex U).obj (injectiveShift I s).obj) r) :
    let k := (representativeRightShift T A I s).inv
    let o := ((onOpenComplex U).commShiftIso s).app I.obj
    (DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} Γ(X,U)) 0).shiftMap
        (ShiftedHom.map k (sections U).rightDerivedFunctorPlus) r (s+r) rfl
        (representativeCocycleClass D U A (injectiveShift I s) r z) =
      representativeCocycleClass D U A I (s+r) ((z.postcomp o.hom).rightUnshift (s+r) (add_comm r s)) :=
  representativeCocycleClass_shift D U A A I (injectiveShift I s) s r (s+r) rfl
    (sh.right A.obj I.obj s).inv (representativeRightShift T A I s).inv
    (representativeRightShift_conjugate T A I s) z _ (rightSectionShortMap sh U A.obj I.obj s r _ rfl z)

private lemma representativeLeftShift_class {H : InternalMaps.{u}} {S : SignedModel H}
    {D : LocalizedModel S} {sh : ShiftComparisons S} (T : TriangulatedComparisons D sh)
    (U : X.Opens) (A : BoundedComplex X) (I : InjectiveComplex X) (s r : ℤ)
    (z : Cocycle ((onOpenComplex U).obj (boundedShift A s).obj)
      ((onOpenComplex U).obj I.obj) r) :
    let k := (representativeLeftShift T A I s).inv
    let o := ((onOpenComplex U).commShiftIso s).app A.obj
    (DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} Γ(X,U)) 0).shiftMap
        (ShiftedHom.map k (sections U).rightDerivedFunctorPlus) r (-s+r) rfl
        (representativeCocycleClass D U (boundedShift A s) I r z) =
      representativeCocycleClass D U A I (-s+r) ((z.precomp o.inv).leftUnshift (-s+r) (by omega)) :=
  representativeCocycleClass_shift D U A (boundedShift A s) I I (-s) r (-s+r) rfl
    (sh.left A.obj I.obj s).inv (representativeLeftShift T A I s).inv
    (representativeLeftShift_conjugate T A I s) z _ (leftSectionShortMap sh U A.obj I.obj s r _ rfl z)


end RepresentativeShifts

section ShiftTransport

private lemma mapShifted_precomp {C D : Type*} [Category* C] [Category* D]
    [HasShift C ℤ] [HasShift D ℤ] (F : C ⥤ D) [F.CommShift ℤ]
    {A B L : C} {s : ℤ} (f : A ⟶ B) (g : ShiftedHom B L s) :
    ShiftedHom.map (f ≫ g) F = F.map f ≫ g.map F := by
  simp only [ShiftedHom.map, Functor.map_comp, Category.assoc]

private lemma mapShifted_postcomp {C D : Type*} [Category* C] [Category* D]
    [HasShift C ℤ] [HasShift D ℤ] (F : C ⥤ D) [F.CommShift ℤ]
    {A B L : C} {s : ℤ} (f : ShiftedHom A B s) (g : B ⟶ L) :
    ShiftedHom.map (f ≫ g⟦s⟧') F = f.map F ≫ (F.map g)⟦s⟧' := by
  simp only [ShiftedHom.map, Functor.map_comp, Category.assoc,
    Functor.commShiftIso_hom_naturality]

private lemma shiftedComp_pre {C : Type*} [Category* C] [HasShift C ℤ]
    {A B L N : C} {a b c : ℤ} (p : A ⟶ B)
    (f : ShiftedHom B L a) (g : ShiftedHom L N b) (h : b + a = c) :
    ShiftedHom.comp (p ≫ f) g h = p ≫ f.comp g h := by
  simp only [ShiftedHom.comp, Category.assoc]

private lemma shiftedComp_mid {C : Type*} [Category* C] [HasShift C ℤ]
    {A B L N : C} {a b c : ℤ} (f : ShiftedHom A B a)
    (p : B ⟶ L) (g : ShiftedHom L N b) (h : b + a = c) :
    ShiftedHom.comp (f ≫ p⟦a⟧') g h = f.comp (p ≫ g) h := by
  simp only [ShiftedHom.comp, Functor.map_comp, Category.assoc]

private lemma shiftedComp_post {C : Type*} [Category* C] [HasShift C ℤ]
    {A B L N : C} {a b c : ℤ} (f : ShiftedHom A B a)
    (g : ShiftedHom B L b) (p : L ⟶ N) (h : b + a = c) :
    ShiftedHom.comp f (g ≫ p⟦b⟧') h = f.comp g h ≫ p⟦c⟧' := by
  simp only [ShiftedHom.comp, Functor.map_comp, Category.assoc]
  have hn := (shiftFunctorAdd' C b a c h).inv.naturality p
  change (shiftFunctor C a).map ((shiftFunctor C b).map p) ≫ _ = _ at hn
  rw [hn]

private lemma coefficientShift_ambient (I : InjectiveComplex X) (s : ℤ) :
    (ShiftedHom.map (representativeCoefficientShift I s).hom DerivedCategory.Plus.ι) ≫
        ((DerivedCategory.Plus.QCompιIso X.Modules).app ⟨I.obj, I.property.1⟩).hom⟦s⟧' =
      ((DerivedCategory.Plus.QCompιIso X.Modules).app
          ⟨(injectiveShift I s).obj, (injectiveShift I s).property.1⟩).hom ≫
        (DerivedCategory.Q.commShiftIso s).hom.app I.obj := by
  let Q := DerivedCategory.Q (C := X.Modules)
  let j := DerivedCategory.Plus.ι (C := X.Modules)
  let e := (DerivedCategory.Plus.QCompιIso X.Modules).app ⟨I.obj, I.property.1⟩
  let e' := (DerivedCategory.Plus.QCompιIso X.Modules).app
    ⟨(injectiveShift I s).obj, (injectiveShift I s).property.1⟩
  let c := (j.commShiftIso s).app ((injectiveQ X).obj I)
  let t := shiftFunctor (DC X) s
  have hi :
      j.map (representativeCoefficientShift I s).hom =
      e'.hom ≫ (Q.commShiftIso s).hom.app I.obj ≫ t.map e.inv ≫ c.inv := by
    change j.map (j.preimage (e'.hom ≫ (Q.commShiftIso s).hom.app I.obj ≫
      t.map e.inv ≫ c.inv)) = _
    exact j.map_preimage _
  change (j.map (representativeCoefficientShift I s).hom ≫ c.hom) ≫ t.map e.hom = _
  rw [hi]
  simp only [Category.assoc, c.inv_hom_id_assoc, ← t.map_comp, e.inv_hom_id]
  have eId : t.map (𝟙 (Q.obj I.obj)) = 𝟙 _ := t.map_id _
  erw [eId]
  exact congrArg (fun q => e'.hom ≫ q) (Category.comp_id _)

private lemma restrictionShift_map {K L : Complex X} {s : ℤ} (U : X.Opens)
    (f : ShiftedHom K L s) :
    let e := (onOpen U).mapDerivedCategoryFactors
    ((f.map DerivedCategory.Q).map (onOpenDerived U)) ≫ (e.hom.app L)⟦s⟧' =
      e.hom.app K ≫ ((f.map (onOpenComplex U)).map DerivedCategory.Q) := by
  have h := ShiftedHom.map_naturality f (onOpen U).mapDerivedCategoryFactors.hom
  rw [ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp, ShiftedHom.comp_map, ShiftedHom.comp_map] at h
  exact h

private lemma coefficientShift_open (U : X.Opens) (I : InjectiveComplex X) (s : ℤ) :
    let F := DerivedCategory.Plus.ι (C := X.Modules) ⋙ onOpenDerived U
    let o := ((onOpenComplex U).commShiftIso s).app I.obj
    (ShiftedHom.map (representativeCoefficientShift I s).hom F) ≫
      (targetOpenModel U I).hom⟦s⟧' =
      (targetOpenModel U (injectiveShift I s)).hom ≫ ShiftedHom.map o.hom DerivedCategory.Q := by
  let t := onOpenDerived U
  let K := I.obj
  let Q := DerivedCategory.Q (C := X.Modules)
  let a := (DerivedCategory.Plus.QCompιIso X.Modules).app ⟨I.obj, I.property.1⟩
  let a' := (DerivedCategory.Plus.QCompιIso X.Modules).app
    ⟨(injectiveShift I s).obj, (injectiveShift I s).property.1⟩
  let g : ShiftedHom (K⟦s⟧) K s := 𝟙 _
  let j := DerivedCategory.Plus.ι (C := X.Modules)
  let b := representativeCoefficientShift I s
  have hg : g.map Q = (Q.commShiftIso s).hom.app K := by simp [g, ShiftedHom.map]
  have h0 : (ShiftedHom.map b.hom j) ≫ a.hom⟦s⟧' = a'.hom ≫ g.map Q :=
    (coefficientShift_ambient I s).trans (congrArg (fun f => a'.hom ≫ f) hg.symm)
  have h := congrArg (fun f : ShiftedHom _ _ s => f.map t) h0
  change ShiftedHom.map (ShiftedHom.map b.hom j ≫ a.hom⟦s⟧') t =
    ShiftedHom.map (a'.hom ≫ g.map Q) t at h
  rw [mapShifted_postcomp t, mapShifted_precomp t, ← ShiftedHom.comp_map] at h
  have hop := restrictionShift_map U g
  change _ ≫ ((onOpen U).mapDerivedCategoryFactors.hom.app K)⟦s⟧' =
    (onOpen U).mapDerivedCategoryFactors.hom.app (K⟦s⟧) ≫
      ((g.map (onOpenComplex U)).map DerivedCategory.Q) at hop
  have hgo : g.map (onOpenComplex U) = ((onOpenComplex U).commShiftIso s).hom.app K := by
    simp [g, ShiftedHom.map]
  rw [hgo] at hop
  change _ ≫ (t.map a.hom ≫ (onOpen U).mapDerivedCategoryFactors.hom.app K)⟦s⟧' =
    (t.map a'.hom ≫ (onOpen U).mapDerivedCategoryFactors.hom.app (K⟦s⟧)) ≫ _
  rw [Functor.map_comp, ← Category.assoc, h]
  simp only [Category.assoc]
  rw [hop]
  rfl

private lemma rightUnshift_cocycleMap {K L L' : Complex X} {s r : ℤ}
    (o : ShiftedHom L' L s) (z : Cocycle K L' r) :
    ShiftedHom.map (Cocycle.equivHomShift.symm ((z.postcomp o).rightUnshift (s + r) (add_comm r s)))
        DerivedCategory.Q =
      (ShiftedHom.map (Cocycle.equivHomShift.symm z) DerivedCategory.Q).comp
        (o.map DerivedCategory.Q) (show s + r = s + r from rfl) := by
  rw [← ShiftedHom.map_comp, CochainShift.rightUnshift_hom,
    Cocycle.equivHomShift_symm_postcomp, ShiftedHom.comp, Category.assoc,
    shiftFunctorAdd'_eq_shiftFunctorAdd]

private lemma cocycleMorphism_asShifted (U : X.Opens) (A : BoundedComplex X)
    (I : InjectiveComplex X) (r : ℤ)
    (z : Cocycle ((onOpenComplex U).obj A.obj) ((onOpenComplex U).obj I.obj) r) :
    cocycleMorphism U A I r z =
      (sourceOpenModel U A).hom ≫ ShiftedHom.map (Cocycle.equivHomShift.symm z) DerivedCategory.Q ≫
        (targetOpenModel U I).inv⟦r⟧' := by
  simp only [cocycleMorphism, ShiftedHom.map, Category.assoc]
  rfl

private lemma rightUnshift_cocycleMorphism (U : X.Opens) (A : BoundedComplex X)
    (I : InjectiveComplex X) (s r : ℤ)
    (z : Cocycle ((onOpenComplex U).obj A.obj)
      ((onOpenComplex U).obj (injectiveShift I s).obj) r) :
    let o := ((onOpenComplex U).commShiftIso s).app I.obj
    let F := DerivedCategory.Plus.ι (C := X.Modules) ⋙ onOpenDerived U
    cocycleMorphism U A I (s + r) ((z.postcomp o.hom).rightUnshift (s + r) (add_comm r s)) =
      ShiftedHom.comp (cocycleMorphism U A (injectiveShift I s) r z)
        (ShiftedHom.map (representativeCoefficientShift I s).hom F) (show s + r = s + r from rfl) := by
  let a := sourceOpenModel U A
  let b := targetOpenModel U I
  let b' := targetOpenModel U (injectiveShift I s)
  let o := ((onOpenComplex U).commShiftIso s).app I.obj
  let Q := DerivedCategory.Q (C := U.toScheme.Modules)
  let F := DerivedCategory.Plus.ι (C := X.Modules) ⋙ onOpenDerived U
  let v := ShiftedHom.map (representativeCoefficientShift I s).hom F
  let w := ShiftedHom.map (Cocycle.equivHomShift.symm z) Q
  have hv := coefficientShift_open U I s
  change v ≫ b.hom⟦s⟧' = b'.hom ≫ ShiftedHom.map o.hom Q at hv
  have hvinv : b'.inv ≫ v = ShiftedHom.map o.hom Q ≫ b.inv⟦s⟧' := by
    apply (cancel_mono (b.hom⟦s⟧')).1
    rw [Category.assoc, hv, Iso.inv_hom_id_assoc, Category.assoc, ← Functor.map_comp,
      Iso.inv_hom_id]
    rw [(shiftFunctor (DC U.toScheme) s).map_id, Category.comp_id]
  dsimp only
  rw [cocycleMorphism_asShifted, cocycleMorphism_asShifted]
  change a.hom ≫ ShiftedHom.map (Cocycle.equivHomShift.symm
      ((z.postcomp o.hom).rightUnshift (s + r) (add_comm r s))) Q ≫ b.inv⟦s + r⟧' =
    ShiftedHom.comp (a.hom ≫ w ≫ b'.inv⟦r⟧') v (show s + r = s + r from rfl)
  rw [rightUnshift_cocycleMap, shiftedComp_pre]
  erw [shiftedComp_mid w b'.inv v, hvinv, shiftedComp_post]

private def shiftedInverse {C : Type*} [Category* C] [HasShift C ℤ]
    {A B : C} {s : ℤ} (e : B ≅ A⟦s⟧) : ShiftedHom A B (-s) :=
  (shiftFunctorCompIsoId C s (-s) (by omega)).inv.app A ≫ e.inv⟦-s⟧'

private lemma map_shiftedInverse {C D : Type*} [Category* C] [Category* D]
    [HasShift C ℤ] [HasShift D ℤ] (F : C ⥤ D) [F.CommShift ℤ]
    {A B : C} {s : ℤ} (e : B ≅ A⟦s⟧) :
    (shiftedInverse e).map F = shiftedInverse (F.mapIso e ≪≫ (F.commShiftIso s).app A) := by
  simp only [shiftedInverse, ShiftedHom.map, Functor.map_comp, Category.assoc,
    F.map_shiftFunctorCompIsoId_inv_app, F.commShiftIso_hom_naturality,
    Iso.trans_inv, Functor.mapIso_inv]
  rw [Iso.inv_hom_id_app_assoc]
  rfl

private lemma shiftedInverse_naturality {C : Type*} [Category* C] [HasShift C ℤ]
    {A B A' B' : C} {s : ℤ} (e : B ≅ A⟦s⟧) (e' : B' ≅ A'⟦s⟧)
    (a : A ⟶ A') (b : B ⟶ B')
    (h : e.hom ≫ a⟦s⟧' = b ≫ e'.hom) :
    shiftedInverse e ≫ b⟦-s⟧' = a ≫ shiftedInverse e' := by
  let J := shiftFunctorCompIsoId C s (-s) (by omega)
  let F := shiftFunctor C (-s)
  have h' : e.inv ≫ b = a⟦s⟧' ≫ e'.inv := by
    apply (cancel_mono e'.hom).mp
    rw [Category.assoc, ← h, e.inv_hom_id_assoc, Category.assoc, e'.inv_hom_id, Category.comp_id]
  change (J.inv.app A ≫ F.map e.inv) ≫ F.map b = a ≫ J.inv.app A' ≫ F.map e'.inv
  rw [Category.assoc, ← F.map_comp, h', F.map_comp, ← Category.assoc]
  have hn := (J.inv.naturality a).symm
  change J.inv.app A ≫ F.map ((shiftFunctor C s).map a) = a ≫ J.inv.app A' at hn
  rw [hn, Category.assoc]

private lemma sourceShift_open (U : X.Opens) (A : BoundedComplex X) (s : ℤ) :
    let F := DerivedCategory.Bounded.ι (C := X.Modules) ⋙ onOpenDerived U
    let o := ((onOpenComplex U).commShiftIso s).app A.obj
    (ShiftedHom.map (representativeSourceShift A s).hom F) ≫ (sourceOpenModel U A).hom⟦s⟧' =
      (sourceOpenModel U (boundedShift A s)).hom ≫ ShiftedHom.map o.hom DerivedCategory.Q := by
  let b := representativeSourceShift A s
  let Q := DerivedCategory.Q (C := X.Modules)
  let j := DerivedCategory.Bounded.ι (C := X.Modules)
  let t := onOpenDerived U
  let K := A.obj
  let G := (boundedQ X).obj A
  let g : ShiftedHom (K⟦s⟧) K s := 𝟙 _
  have hi : ShiftedHom.map b.hom j = g.map Q := by
    change j.map b.hom ≫ (j.commShiftIso s).hom.app G =
      Q.map (𝟙 (K⟦s⟧)) ≫ (Q.commShiftIso s).hom.app K
    have hmap : j.map b.hom =
        (Q.commShiftIso s).hom.app K ≫ (j.commShiftIso s).inv.app G := by
      change j.map (j.preimage (X := (boundedQ X).obj (boundedShift A s)) (Y := G⟦s⟧) ((Q.commShiftIso s).hom.app K ≫
        (j.commShiftIso s).inv.app G)) = _
      exact j.map_preimage _
    rw [hmap, Category.assoc, Iso.inv_hom_id_app, Q.map_id]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  have hop := restrictionShift_map U g
  change ((g.map Q).map t) ≫ (sourceOpenModel U A).hom⟦s⟧' =
    (sourceOpenModel U (boundedShift A s)).hom ≫
      ((g.map (onOpenComplex U)).map DerivedCategory.Q) at hop
  have hgo : g.map (onOpenComplex U) = ((onOpenComplex U).commShiftIso s).hom.app K := by
    simp [g, ShiftedHom.map]
  rw [hgo] at hop
  dsimp only
  rw [ShiftedHom.comp_map]
  change ShiftedHom.map (ShiftedHom.map b.hom j) t ≫ _ = _
  rw [hi]
  exact hop

private lemma leftUnshift_cocycleHom {K K' L : Complex X} {s r : ℤ}
    (o : K' ≅ K⟦s⟧) (z : Cocycle K' L r) :
    Cocycle.equivHomShift.symm ((z.precomp o.inv).leftUnshift (-s + r) (by omega)) =
      (s * r + s * (s - 1) / 2).negOnePow •
        ShiftedHom.comp (shiftedInverse o) (Cocycle.equivHomShift.symm z)
          (show r + -s = -s + r from add_comm r (-s)) := by
  let z' := z.precomp o.inv
  have he : Cocycle.equivHomShift.symm z' = o.inv ≫ Cocycle.equivHomShift.symm z :=
    Cocycle.equivHomShift_symm_precomp z o.inv
  change Cocycle.equivHomShift.symm (z'.leftUnshift (-s + r) (by omega)) = _
  unfold ShiftedHom.comp shiftedInverse
  rw [Category.assoc, ← Functor.map_comp_assoc, ← he]
  apply HomologicalComplex.Hom.ext
  funext p
  simp only [shiftFunctorCompIsoId, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app,
    HomologicalComplex.comp_f, CochainComplex.shiftFunctorZero_inv_app_f,
    CochainComplex.shiftFunctorAdd'_hom_app_f', CochainComplex.shiftFunctorAdd'_inv_app_f',
    CochainComplex.shiftFunctor_map_f', HomologicalComplex.units_smul_f_apply,
    Cocycle.equivHomShift_symm_apply, Cocycle.homOf_f, Cocycle.rightShift_coe, Cocycle.leftUnshift_coe]
  rw [Cochain.rightShift_v _ _ _ _ _ _ _ (p + (-s + r)) rfl,
    Cochain.rightShift_v _ _ _ _ _ _ _ (p + -s + r) rfl,
    Cochain.leftUnshift_v _ _ _ _ _ _ (p + -s) (by omega)]
  have hv := Cochain.v_comp_XIsoOfEq_hom (z' : Cochain (K⟦s⟧) L r)
    (p + -s) (p + (-s + r)) (p + -s + r) (by omega) (by omega)
  rw [← hv]
  simp only [CochainComplex.shiftFunctorObjXIso, HomologicalComplex.XIsoOfEq, eqToIso,
    Category.assoc, eqToHom_trans, Linear.units_smul_comp]

private lemma leftUnshift_cocycleMap {K K' L : Complex X} {s r : ℤ}
    (o : K' ≅ K⟦s⟧) (z : Cocycle K' L r) :
    ShiftedHom.map (Cocycle.equivHomShift.symm ((z.precomp o.inv).leftUnshift (-s + r) (by omega)))
        DerivedCategory.Q =
      (s * r + s * (s - 1) / 2).negOnePow • ShiftedHom.comp
        (ShiftedHom.map (shiftedInverse o) DerivedCategory.Q)
        (ShiftedHom.map (Cocycle.equivHomShift.symm z) DerivedCategory.Q)
        (show r + -s = -s + r from add_comm r (-s)) := by
  rw [leftUnshift_cocycleHom, ← ShiftedHom.map_comp]
  simp only [ShiftedHom.map, Functor.map_units_smul, Linear.units_smul_comp]

private lemma oppositeTranspose_rep {C : Type*} [Category* C] [HasShift C ℤ]
    {A B : C} {s a : ℤ} (h : s + a = 0) (e : B ≅ A⟦a⟧) :
    let o := (shiftFunctorOpIso C s a h).app (op A)
    let k : ShiftedHom (op B) (op A) s := (o ≪≫ Iso.op e).inv
    ((shiftFunctorCompIsoId C (-s) s (by omega)).inv.app A ≫ k.unop⟦s⟧') =
      (shiftFunctorCompIsoId C a s (by omega)).inv.app A ≫ e.inv⟦s⟧' := by
  obtain rfl : a = -s := by omega
  simp [shiftFunctorOpIso]
  have hi := (shiftFunctor C s).map_id ((shiftFunctor C (-s)).obj A)
  erw [hi, Category.id_comp]


private lemma sourceInverse_open (U : X.Opens) (A : BoundedComplex X) (s : ℤ) :
    let F := DerivedCategory.Bounded.ι (C := X.Modules) ⋙ onOpenDerived U
    let o := ((onOpenComplex U).commShiftIso s).app A.obj
    (ShiftedHom.map (shiftedInverse (representativeSourceShift A s)) F) ≫
      (sourceOpenModel U (boundedShift A s)).hom⟦-s⟧' =
      (sourceOpenModel U A).hom ≫ ShiftedHom.map (shiftedInverse o) DerivedCategory.Q := by
  dsimp only
  rw [map_shiftedInverse, map_shiftedInverse]
  apply shiftedInverse_naturality
  exact sourceShift_open U A s

private lemma leftUnshift_cocycleMorphism (U : X.Opens) (A : BoundedComplex X)
    (I : InjectiveComplex X) (s r : ℤ)
    (z : Cocycle ((onOpenComplex U).obj (boundedShift A s).obj)
      ((onOpenComplex U).obj I.obj) r) :
    let o := ((onOpenComplex U).commShiftIso s).app A.obj
    let F := DerivedCategory.Bounded.ι (C := X.Modules) ⋙ onOpenDerived U
    cocycleMorphism U A I (-s + r) ((z.precomp o.inv).leftUnshift (-s + r) (by omega)) =
      (s * r + s * (s - 1) / 2).negOnePow • ShiftedHom.comp
        (ShiftedHom.map (shiftedInverse (representativeSourceShift A s)) F)
        (cocycleMorphism U (boundedShift A s) I r z) (add_comm r (-s)) := by
  let a := sourceOpenModel U A
  let a' := sourceOpenModel U (boundedShift A s)
  let b := targetOpenModel U I
  let o := ((onOpenComplex U).commShiftIso s).app A.obj
  let Q := DerivedCategory.Q (C := U.toScheme.Modules)
  let F := DerivedCategory.Bounded.ι (C := X.Modules) ⋙ onOpenDerived U
  let v := ShiftedHom.map (shiftedInverse (representativeSourceShift A s)) F
  let w := ShiftedHom.map (Cocycle.equivHomShift.symm z) Q
  have hv := sourceInverse_open U A s
  change v ≫ a'.hom⟦-s⟧' = a.hom ≫ ShiftedHom.map (shiftedInverse o) Q at hv
  dsimp only
  rw [cocycleMorphism_asShifted, cocycleMorphism_asShifted]
  change a.hom ≫ ShiftedHom.map (Cocycle.equivHomShift.symm
      ((z.precomp o.inv).leftUnshift (-s + r) (by omega))) Q ≫ b.inv⟦-s + r⟧' =
    (s * r + s * (s - 1) / 2).negOnePow •
      ShiftedHom.comp v (a'.hom ≫ w ≫ b.inv⟦r⟧') (add_comm r (-s))
  rw [leftUnshift_cocycleMap]
  simp only [Linear.units_smul_comp, Linear.comp_units_smul]
  congr 1
  erw [← shiftedComp_mid v a'.hom, hv, shiftedComp_pre a.hom, shiftedComp_post]

private def sectionShiftMap (U : X.Opens) {K L : DerivedCategory.Plus X.Modules}
    {s : ℤ} (k : ShiftedHom K L s) (r : ℤ) :
    (hypercohomology U r).obj K ⟶ (hypercohomology U (s + r)).obj L :=
  (DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} Γ(X,U)) 0).shiftMap
    (k.map (sections U).rightDerivedFunctorPlus) r (s + r) rfl

private lemma sectionShiftMap_formula (U : X.Opens) {K L : DerivedCategory.Plus X.Modules}
    {s : ℤ} (k : ShiftedHom K L s) (r : ℤ) :
    sectionShiftMap U k r =
      (hypercohomology U r).map k ≫ (hypercohomologyShift U L s r).hom := by
  simp only [sectionShiftMap, Functor.shiftMap, ShiftedHom.map, Functor.map_comp,
    hypercohomologyShift, Iso.trans_hom, Category.assoc]
  rfl

private lemma sectionShiftMap_pre (U : X.Opens) {K L N : DerivedCategory.Plus X.Modules}
    {s : ℤ} (f : K ⟶ L) (g : ShiftedHom L N s) (r : ℤ) :
    sectionShiftMap U (f ≫ g) r =
      (hypercohomology U r).map f ≫ sectionShiftMap U g r := by
  simp only [sectionShiftMap_formula, Functor.map_comp, Category.assoc]

private lemma sectionShiftMap_post (U : X.Opens) {K L N : DerivedCategory.Plus X.Modules}
    {s : ℤ} (f : ShiftedHom K L s) (g : L ⟶ N) (r : ℤ) :
    sectionShiftMap U (f ≫ g⟦s⟧') r =
      sectionShiftMap U f r ≫ (hypercohomology U (s + r)).map g := by
  simp only [sectionShiftMap, mapShifted_postcomp, Functor.shiftMap_comp]
  rfl

private lemma fixedSourceIso_refl {H : InternalMaps.{u}} {S : SignedModel H}
    (D : LocalizedModel S) (G : DerivedCategory.Bounded X.Modules) :
    (fixedSourceIso D (Iso.refl G)).hom = 𝟙 _ := by
  apply NatTrans.ext
  funext M
  change (D.rHom X).map (X := (op G, M)) (Y := (op G, M)) ((𝟙 G).op, 𝟙 M) = 𝟙 _
  exact (D.rHom X).map_id (op G, M)

private lemma fixedCoefficientIso_refl {H : InternalMaps.{u}} {S : SignedModel H}
    (D : LocalizedModel S) (M : DerivedCategory.Plus X.Modules) :
    (fixedCoefficientIso D (Iso.refl M)).hom = 𝟙 _ := by
  apply NatTrans.ext
  funext G
  change (D.rHom X).map (X := (G, M)) (Y := (G, M)) (𝟙 G, 𝟙 M) = 𝟙 _
  exact (D.rHom X).map_id (G, M)

private lemma normalizedSecond_compatible {H : InternalMaps.{u}} {S : SignedModel H}
    {D : LocalizedModel S} {sh : ShiftComparisons S}
    (T : TriangulatedComparisons D sh) (G : DerivedCategory.Bounded X.Modules) :
    ∃ (A : BoundedComplex X) (e : (boundedQ X).obj A ≅ G),
      letI := (normalizeShifts T).secondShift ((boundedQ X).obj A)
      letI := (normalizeShifts T).secondShift G
      NatTrans.CommShift (fixedSourceIso D e).hom ℤ := by
  classical
  by_cases h : ∃ A : BoundedComplex X, (boundedQ X).obj A = G
  · obtain ⟨A, rfl⟩ := h
    refine ⟨A, Iso.refl _, ?_⟩
    rw [fixedSourceIso_refl]
    letI := (normalizeShifts T).secondShift ((boundedQ X).obj A)
    infer_instance
  · let A := (boundedQ X).objPreimage G
    let e := (boundedQ X).objObjPreimageIso G
    refine ⟨A, e, ?_⟩
    have hA : ∃ B : BoundedComplex X, (boundedQ X).obj B = (boundedQ X).obj A := ⟨A, rfl⟩
    letI := T.secondShift ((boundedQ X).obj A)
    have ha : (normalizedSecond T ((boundedQ X).obj A)).1 = T.secondShift ((boundedQ X).obj A) := by
      simp [normalizedSecond, hA]
    have hg : (normalizedSecond T G).1 = Functor.CommShift.ofIso (fixedSourceIso D e) ℤ := by
      simp [normalizedSecond, h, A, e]
    change @NatTrans.CommShift _ _ _ _ _ _ (fixedSourceIso D e).hom ℤ _ _ _
      (normalizedSecond T ((boundedQ X).obj A)).1 (normalizedSecond T G).1
    rw [ha, hg]
    exact Functor.CommShift.ofIso_compatibility (fixedSourceIso D e) ℤ

private lemma normalizedFirst_compatible {H : InternalMaps.{u}} {S : SignedModel H}
    {D : LocalizedModel S} {sh : ShiftComparisons S}
    (T : TriangulatedComparisons D sh) (M : DerivedCategory.Plus X.Modules) :
    ∃ (I : InjectiveComplex X) (e : (injectiveQ X).obj I ≅ M),
      letI := (normalizeShifts T).firstShift ((injectiveQ X).obj I)
      letI := (normalizeShifts T).firstShift M
      NatTrans.CommShift (fixedCoefficientIso D e).hom ℤ := by
  classical
  by_cases h : ∃ I : InjectiveComplex X, (injectiveQ X).obj I = M
  · obtain ⟨I, rfl⟩ := h
    refine ⟨I, Iso.refl _, ?_⟩
    rw [fixedCoefficientIso_refl]
    letI := (normalizeShifts T).firstShift ((injectiveQ X).obj I)
    infer_instance
  · let I := (injectiveQ X).objPreimage M
    let e := (injectiveQ X).objObjPreimageIso M
    refine ⟨I, e, ?_⟩
    have hI : ∃ J : InjectiveComplex X, (injectiveQ X).obj J = (injectiveQ X).obj I := ⟨I, rfl⟩
    letI := T.firstShift ((injectiveQ X).obj I)
    have hi : (normalizedFirst T ((injectiveQ X).obj I)).1 = T.firstShift ((injectiveQ X).obj I) := by
      simp [normalizedFirst, hI]
    have hm : (normalizedFirst T M).1 = Functor.CommShift.ofIso (fixedCoefficientIso D e) ℤ := by
      simp [normalizedFirst, h, I, e]
    change @NatTrans.CommShift _ _ _ _ _ _ (fixedCoefficientIso D e).hom ℤ _ _ _
      (normalizedFirst T ((injectiveQ X).obj I)).1 (normalizedFirst T M).1
    rw [hi, hm]
    exact Functor.CommShift.ofIso_compatibility (fixedCoefficientIso D e) ℤ

private def oppositeTranspose {C : Type*} [Category* C] [HasShift C ℤ]
    {A B : Cᵒᵖ} {s : ℤ} (k : ShiftedHom B A s) : ShiftedHom A.unop B.unop s :=
  (shiftFunctorCompIsoId C (-s) s (by omega)).inv.app A.unop ≫ k.unop⟦s⟧'

private lemma oppositeTranspose_pre {C : Type*} [Category* C] [HasShift C ℤ]
    {A B L : Cᵒᵖ} {s : ℤ} (f : L ⟶ B) (k : ShiftedHom B A s) :
    oppositeTranspose (f ≫ k) = oppositeTranspose k ≫ f.unop⟦s⟧' := by
  simp only [oppositeTranspose, unop_comp, Functor.map_comp, Category.assoc]

private lemma oppositeTranspose_post {C : Type*} [Category* C] [HasShift C ℤ]
    {A B L : Cᵒᵖ} {s : ℤ} (k : ShiftedHom B A s) (f : A ⟶ L) :
    oppositeTranspose (k ≫ f⟦s⟧') = f.unop ≫ oppositeTranspose k := by
  let J := shiftFunctorCompIsoId C (-s) s (by omega)
  change J.inv.app L.unop ≫
    (shiftFunctor C s).map ((shiftFunctor C (-s)).map f.unop ≫ k.unop) = _
  rw [Functor.map_comp, ← Category.assoc]
  have hn := (J.inv.naturality f.unop).symm
  change J.inv.app L.unop ≫ (shiftFunctor C s).map ((shiftFunctor C (-s)).map f.unop) =
    f.unop ≫ J.inv.app A.unop at hn
  rw [hn, Category.assoc]
  rfl

private lemma oppositeTranspose_id {C : Type*} [Category* C] [HasShift C ℤ]
    (A : Cᵒᵖ) (s : ℤ) :
    oppositeTranspose (show ShiftedHom (A⟦s⟧) A s from 𝟙 _) =
      (shiftFunctorCompIsoId C (-s) s (by omega)).inv.app A.unop := by
  change _ ≫ (shiftFunctor C s).map ((𝟙 (A⟦s⟧)).unop) = _
  rw [unop_id]
  erw [(shiftFunctor C s).map_id (A.unop⟦-s⟧), Category.comp_id]

private lemma comparisonRight_onRepresentative (h : flasqueHomType.{u}) (E : ShiftedMorphisms.{u})
    {H : InternalMaps.{u}} {S : SignedModel H} {D : LocalizedModel S} {sh : ShiftComparisons S}
    (T : TriangulatedComparisons D sh) (U : X.Opens) (A : BoundedComplex X)
    (I : InjectiveComplex X) (s r : ℤ)
    (x : (hypercohomology U r).obj (representativeValue D A (injectiveShift I s))) :
    let G := (boundedQ X).obj A
    let F := D.second G
    letI := T.secondShift G
    let j := DerivedCategory.Plus.ι (C := X.Modules) ⋙ onOpenDerived U
    let k := (representativeCoefficientShift I s).hom
    linearComparison h E D U G ((injectiveQ X).obj I) (s + r)
      (sectionShiftMap U (ShiftedHom.map k F) r x) =
      ShiftedHom.comp
        (linearComparison h E D U G ((injectiveQ X).obj (injectiveShift I s)) r x)
        (ShiftedHom.map k j) (rfl : s + r = s + r) := by
  let G := (boundedQ X).obj A
  let F := D.second G
  letI := T.secondShift G
  let k := (representativeCoefficientShift I s).hom
  have hk : ShiftedHom.map k F = (representativeRightShift T A I s).inv := rfl
  obtain ⟨z, rfl⟩ := representativeCocycleClass_surjective h D U A (injectiveShift I s) r x
  dsimp only
  rw [hk]
  have hr := representativeRightShift_class T U A I s r z
  change sectionShiftMap U (representativeRightShift T A I s).inv r
    (representativeCocycleClass D U A (injectiveShift I s) r z) = _ at hr
  erw [hr]
  change linearComparison h E D U G ((injectiveQ X).obj I) (s + r)
      (modelSectionMap D U A I (s + r) _) =
      ShiftedHom.comp (linearComparison h E D U G ((injectiveQ X).obj (injectiveShift I s)) r
        (modelSectionMap D U A (injectiveShift I s) r _)) _ rfl
  rw [linearComparison_onCocycle, linearComparison_onCocycle]
  exact rightUnshift_cocycleMorphism U A I s r z

private def representativeOppositeShift (A : BoundedComplex X) (s a : ℤ) (hs : s = -a) :
    ShiftedHom (op ((boundedQ X).obj (boundedShift A a))) (op ((boundedQ X).obj A)) s :=
  (((shiftFunctorOpIso _ s a (by omega)).app (op ((boundedQ X).obj A))) ≪≫
    Iso.op (representativeSourceShift A a)).inv

private lemma comparisonLeft_onRepresentative (h : flasqueHomType.{u}) (E : ShiftedMorphisms.{u})
    {H : InternalMaps.{u}} {S : SignedModel H} {D : LocalizedModel S} {sh : ShiftComparisons S}
    (T : TriangulatedComparisons D sh) (U : X.Opens) (A : BoundedComplex X)
    (I : InjectiveComplex X) (s a r : ℤ) (hs : s = -a)
    (x : (hypercohomology U r).obj (representativeValue D (boundedShift A a) I)) :
    let M := (injectiveQ X).obj I
    let F := D.first M
    letI := T.firstShift M
    let j := DerivedCategory.Bounded.ι (C := X.Modules) ⋙ onOpenDerived U
    let k := representativeOppositeShift A s a hs
    linearComparison h E D U ((boundedQ X).obj A) M (s + r)
      (sectionShiftMap U (ShiftedHom.map k F) r x) =
      (a * r + a * (a - 1) / 2).negOnePow • ShiftedHom.comp
        (ShiftedHom.map (oppositeTranspose k) j)
        (linearComparison h E D U ((boundedQ X).obj (boundedShift A a)) M r x)
        (add_comm r s) := by
  subst s
  let M := (injectiveQ X).obj I
  let F := D.first M
  letI := T.firstShift M
  let k := representativeOppositeShift A (-a) a rfl
  have hk : ShiftedHom.map k F = (representativeLeftShift T A I a).inv := rfl
  obtain ⟨z, rfl⟩ := representativeCocycleClass_surjective h D U (boundedShift A a) I r x
  dsimp only
  rw [hk]
  have hz := representativeLeftShift_class T U A I a r z
  change sectionShiftMap U (representativeLeftShift T A I a).inv r
    (representativeCocycleClass D U (boundedShift A a) I r z) = _ at hz
  erw [hz]
  change linearComparison h E D U ((boundedQ X).obj A) M (-a + r)
      (modelSectionMap D U A I (-a + r) _) = _ • ShiftedHom.comp _
        (linearComparison h E D U ((boundedQ X).obj (boundedShift A a)) M r
          (modelSectionMap D U (boundedShift A a) I r _)) _
  rw [linearComparison_onCocycle, linearComparison_onCocycle]
  have hop := oppositeTranspose_rep (s := -a) (a := a) (by omega) (representativeSourceShift A a)
  change oppositeTranspose k = shiftedInverse (representativeSourceShift A a) at hop
  erw [hop]
  exact leftUnshift_cocycleMorphism U A I a r z

private lemma sectionShiftMap_naturality {C : Type*} [Category* C] [HasShift C ℤ]
    {F G : C ⥤ DerivedCategory.Plus X.Modules} [F.CommShift ℤ] [G.CommShift ℤ]
    (α : F ⟶ G) [NatTrans.CommShift α ℤ] (U : X.Opens)
    {A B : C} {s : ℤ} (k : ShiftedHom A B s) (r : ℤ) :
    (hypercohomology U r).map (α.app A) ≫ sectionShiftMap U (k.map G) r =
      sectionShiftMap U (k.map F) r ≫ (hypercohomology U (s + r)).map (α.app B) := by
  have hh := ShiftedHom.map_naturality k α
  rw [ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp] at hh
  rw [← sectionShiftMap_pre, ← sectionShiftMap_post, hh]

private lemma comparison_post (h : flasqueHomType.{u}) (E : ShiftedMorphisms.{u})
    {H : InternalMaps.{u}} {S : SignedModel H} (D : LocalizedModel S)
    (U : X.Opens) (G : DerivedCategory.Bounded X.Modules) {M N : DerivedCategory.Plus X.Modules}
    (f : M ⟶ N) (r : ℤ) (x : (hypercohomology U r).obj ((D.second G).obj M)) :
    linearComparison h E D U G N r ((hypercohomology U r).map ((D.second G).map f) x) =
      linearComparison h E D U G M r x ≫
        ((DerivedCategory.Plus.ι (C := X.Modules) ⋙ onOpenDerived U).map f)⟦r⟧' := by
  have hh := linearComparison_naturality h E D U (𝟙 G) f r x
  rw [DerivedCategory.Bounded.ι.map_id, (onOpenDerived U).map_id, Category.id_comp] at hh
  exact hh

private lemma comparison_pre (h : flasqueHomType.{u}) (E : ShiftedMorphisms.{u})
    {H : InternalMaps.{u}} {S : SignedModel H} (D : LocalizedModel S)
    (U : X.Opens) (M : DerivedCategory.Plus X.Modules) {A B : (DerivedCategory.Bounded X.Modules)ᵒᵖ}
    (f : A ⟶ B) (r : ℤ) (x : (hypercohomology U r).obj ((D.first M).obj A)) :
    linearComparison h E D U B.unop M r ((hypercohomology U r).map ((D.first M).map f) x) =
      (DerivedCategory.Bounded.ι (C := X.Modules) ⋙ onOpenDerived U).map f.unop ≫
        linearComparison h E D U A.unop M r x := by
  have hh := linearComparison_naturality h E D U f.unop (𝟙 M) r x
  rw [DerivedCategory.Plus.ι.map_id, (onOpenDerived U).map_id,
    (shiftFunctor (DC U.toScheme) r).map_id, Category.comp_id] at hh
  exact hh

-- Factor the shifted coefficient map through the shift of an injective representative.
private lemma comparisonRight_of_representativeSource (h : flasqueHomType.{u})
    (E : ShiftedMorphisms.{u}) {H : InternalMaps.{u}} {S : SignedModel H}
    {D : LocalizedModel S} {sh : ShiftComparisons S} (T : TriangulatedComparisons D sh)
    (U : X.Opens) (A : BoundedComplex X) {N M : DerivedCategory.Plus X.Modules} {s : ℤ}
    (k : ShiftedHom N M s) (r : ℤ)
    (x : (hypercohomology U r).obj ((D.second ((boundedQ X).obj A)).obj N)) :
    let G := (boundedQ X).obj A
    let F := D.second G
    letI := T.secondShift G
    let j := DerivedCategory.Plus.ι (C := X.Modules) ⋙ onOpenDerived U
    linearComparison h E D U G M (s + r) (sectionShiftMap U (k.map F) r x) =
      ShiftedHom.comp (linearComparison h E D U G N r x) (k.map j) (rfl : s + r = s + r) := by
  let G := (boundedQ X).obj A
  let F := D.second G
  letI := T.secondShift G
  let j := DerivedCategory.Plus.ι (C := X.Modules) ⋙ onOpenDerived U
  let I := (injectiveQ X).objPreimage M
  let e := (injectiveQ X).objObjPreimageIso M
  let b := representativeCoefficientShift I s
  let d := k ≫ e.inv⟦s⟧' ≫ b.inv
  have hd : d ≫ b.hom ≫ e.hom⟦s⟧' = k := by
    simp only [d, Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp, e.inv_hom_id]
    rw [(shiftFunctor _ s).map_id, Category.comp_id]
  have hk {C : Type (u+1)} [Category.{u+1} C] [HasShift C ℤ]
      (L : DerivedCategory.Plus X.Modules ⥤ C) [L.CommShift ℤ] :
      k.map L = L.map d ≫ ShiftedHom.map b.hom L ≫ (L.map e.hom)⟦s⟧' := by
    rw [← mapShifted_postcomp, ← mapShifted_precomp, hd]
  have hf := hk F
  have hj := hk j
  change linearComparison h E D U G M (s + r) (sectionShiftMap U (k.map F) r x) =
    ShiftedHom.comp (linearComparison h E D U G N r x) (k.map j) rfl
  erw [hf, sectionShiftMap_pre U (F.map d), sectionShiftMap_post U (ShiftedHom.map b.hom F)]
  simp only [ModuleCat.comp_apply]
  erw [comparison_post h E D U G e.hom, comparisonRight_onRepresentative h E T U A I s r,
    comparison_post h E D U G d, hj]
  let x' := linearComparison h E D U G N r x
  let v := ShiftedHom.map b.hom j
  change ShiftedHom.comp (x' ≫ (j.map d)⟦r⟧') v rfl ≫ (j.map e.hom)⟦s + r⟧' =
    ShiftedHom.comp x' (j.map d ≫ v ≫ (j.map e.hom)⟦s⟧') rfl
  rw [shiftedComp_mid x' (j.map d) v, ← shiftedComp_post x' (j.map d ≫ v) (j.map e.hom),
    Category.assoc]

-- In the opposite category, the same factorization transports in the source variable.
private lemma comparisonLeft_of_representativeCoefficient (h : flasqueHomType.{u})
    (E : ShiftedMorphisms.{u}) {H : InternalMaps.{u}} {S : SignedModel H}
    {D : LocalizedModel S} {sh : ShiftComparisons S} (T : TriangulatedComparisons D sh)
    (U : X.Opens) (I : InjectiveComplex X) {N G : (DerivedCategory.Bounded X.Modules)ᵒᵖ} {s : ℤ}
    (k : ShiftedHom N G s) (r : ℤ)
    (x : (hypercohomology U r).obj ((D.first ((injectiveQ X).obj I)).obj N)) :
    let M := (injectiveQ X).obj I
    let F := D.first M
    letI := T.firstShift M
    let j := DerivedCategory.Bounded.ι (C := X.Modules) ⋙ onOpenDerived U
    linearComparison h E D U G.unop M (s + r) (sectionShiftMap U (k.map F) r x) =
      ((-s) * r + (-s) * ((-s) - 1) / 2).negOnePow • ShiftedHom.comp
        ((oppositeTranspose k).map j) (linearComparison h E D U N.unop M r x) (add_comm r s) := by
  let M := (injectiveQ X).obj I
  let F := D.first M
  letI := T.firstShift M
  let j := DerivedCategory.Bounded.ι (C := X.Modules) ⋙ onOpenDerived U
  let A := (boundedQ X).objPreimage G.unop
  let e : op ((boundedQ X).obj A) ≅ G := Iso.op ((boundedQ X).objObjPreimageIso G.unop).symm
  let b := representativeOppositeShift A s (-s) (by omega)
  let bIso := (((shiftFunctorOpIso _ s (-s) (by omega)).app (op ((boundedQ X).obj A))) ≪≫
    Iso.op (representativeSourceShift A (-s))).symm
  let d := k ≫ e.inv⟦s⟧' ≫ bIso.inv
  have hd : d ≫ b ≫ e.hom⟦s⟧' = k := by
    change d ≫ bIso.hom ≫ e.hom⟦s⟧' = k
    simp only [d, Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp, e.inv_hom_id]
    rw [(shiftFunctor _ s).map_id, Category.comp_id]
  have hk : k.map F = F.map d ≫ ShiftedHom.map b F ≫ (F.map e.hom)⟦s⟧' := by
    rw [← mapShifted_postcomp, ← mapShifted_precomp, hd]
  have ht : (oppositeTranspose k).map j =
      j.map e.hom.unop ≫ (oppositeTranspose b).map j ≫ (j.map d.unop)⟦s⟧' := by
    rw [← hd, oppositeTranspose_pre d, oppositeTranspose_post]
    rw [mapShifted_postcomp j, mapShifted_precomp j, Category.assoc]
  dsimp only
  erw [hk, sectionShiftMap_pre, sectionShiftMap_post]
  simp only [ModuleCat.comp_apply]
  erw [comparison_pre h E D U M e.hom, comparisonLeft_onRepresentative h E T U A I s (-s) r (by omega),
    comparison_pre h E D U M d, ht]
  erw [Linear.comp_units_smul]
  congr 1
  erw [shiftedComp_pre (j.map e.hom.unop), shiftedComp_mid (ShiftedHom.map (oppositeTranspose b) j)]

-- The choice of shifts commutes with an isomorphism from a fixed source representative.
private lemma comparisonRight_forShiftedMap (h : flasqueHomType.{u})
    (E : ShiftedMorphisms.{u}) {H : InternalMaps.{u}} {S : SignedModel H}
    {D : LocalizedModel S} {sh : ShiftComparisons S} (T : TriangulatedComparisons D sh)
    (U : X.Opens) (G : DerivedCategory.Bounded X.Modules)
    {N M : DerivedCategory.Plus X.Modules} {s : ℤ} (k : ShiftedHom N M s) (r : ℤ)
    (x : (hypercohomology U r).obj ((D.second G).obj N)) :
    let F := D.second G
    letI := (normalizeShifts T).secondShift G
    let j := DerivedCategory.Plus.ι (C := X.Modules) ⋙ onOpenDerived U
    linearComparison h E D U G M (s + r) (sectionShiftMap U (k.map F) r x) =
      ShiftedHom.comp (linearComparison h E D U G N r x) (k.map j) (rfl : s + r = s + r) := by
  let T' := normalizeShifts T
  obtain ⟨A, e, he⟩ := normalizedSecond_compatible T G
  let G₀ := (boundedQ X).obj A
  let F₀ := D.second G₀
  let F := D.second G
  let α := fixedSourceIso D e
  letI : F₀.CommShift ℤ := T'.secondShift G₀
  letI : F.CommShift ℤ := T'.secondShift G
  haveI : NatTrans.CommShift α.hom ℤ := he
  let Q := hypercohomology U r
  let L := hypercohomology U (s + r)
  let j := DerivedCategory.Plus.ι (C := X.Modules) ⋙ onOpenDerived U
  let i := DerivedCategory.Bounded.ι (C := X.Modules) ⋙ onOpenDerived U
  let v := k.map j
  let q := i.map e.inv
  let eN := (Q.mapIso (α.app N)).toLinearEquiv
  let y := eN.symm x
  have hy : Q.map (α.hom.app N) y = x := eN.apply_symm_apply x
  let w := sectionShiftMap U (k.map F₀) r y
  have hn : sectionShiftMap U (k.map F) r (Q.map (α.hom.app N) y) =
      L.map (α.hom.app M) w :=
    congrArg (fun f => f y) (sectionShiftMap_naturality α.hom U k r)
  have hn' : sectionShiftMap U (k.map F) r x = L.map (α.hom.app M) w :=
    (congrArg (fun z => sectionShiftMap U (k.map F) r z) hy).symm.trans hn
  let C := linearComparison h E D U G M (s + r)
  let p := linearComparison h E D U G₀ N r y
  have hpre : C (L.map (α.hom.app M) w) = q ≫ linearComparison h E D U G₀ M (s + r) w :=
    comparison_pre h E D U M (A := op G₀) (B := op G) e.inv.op (s + r) w
  have hpre' : linearComparison h E D U G N r x = q ≫ p :=
    (congrArg (linearComparison h E D U G N r) hy).symm.trans
      (comparison_pre h E D U N (A := op G₀) (B := op G) e.inv.op r y)
  have hp : linearComparison h E D U G₀ M (s + r) w = ShiftedHom.comp p v rfl :=
    comparisonRight_of_representativeSource h E T' U A k r y
  change C (sectionShiftMap U (k.map F) r x) =
    ShiftedHom.comp (linearComparison h E D U G N r x) v rfl
  calc
    _ = C (L.map (α.hom.app M) w) := congrArg C hn'
    _ = q ≫ linearComparison h E D U G₀ M (s + r) w := hpre
    _ = q ≫ ShiftedHom.comp p v rfl := congrArg (fun f => q ≫ f) hp
    _ = ShiftedHom.comp (q ≫ p) v rfl := (shiftedComp_pre q p v rfl).symm
    _ = _ := congrArg (fun f => ShiftedHom.comp f v rfl) hpre'.symm

-- Transport with a fixed coefficient representative retains the sign of the source shift.
private lemma comparisonLeft_forShiftedMap (h : flasqueHomType.{u})
    (E : ShiftedMorphisms.{u}) {H : InternalMaps.{u}} {S : SignedModel H}
    {D : LocalizedModel S} {sh : ShiftComparisons S} (T : TriangulatedComparisons D sh)
    (U : X.Opens) (M : DerivedCategory.Plus X.Modules)
    {N G : (DerivedCategory.Bounded X.Modules)ᵒᵖ} {s : ℤ} (k : ShiftedHom N G s) (r : ℤ)
    (x : (hypercohomology U r).obj ((D.first M).obj N)) :
    let F := D.first M
    letI := (normalizeShifts T).firstShift M
    let j := DerivedCategory.Bounded.ι (C := X.Modules) ⋙ onOpenDerived U
    linearComparison h E D U G.unop M (s + r) (sectionShiftMap U (k.map F) r x) =
      ((-s) * r + (-s) * ((-s) - 1) / 2).negOnePow • ShiftedHom.comp
        ((oppositeTranspose k).map j) (linearComparison h E D U N.unop M r x) (add_comm r s) := by
  let T' := normalizeShifts T
  obtain ⟨I, e, he⟩ := normalizedFirst_compatible T M
  let M₀ := (injectiveQ X).obj I
  let F₀ := D.first M₀
  let F := D.first M
  let α := fixedCoefficientIso D e
  letI : F₀.CommShift ℤ := T'.firstShift M₀
  letI : F.CommShift ℤ := T'.firstShift M
  haveI : NatTrans.CommShift α.hom ℤ := he
  let Q := hypercohomology U r
  let L := hypercohomology U (s + r)
  let j := DerivedCategory.Bounded.ι (C := X.Modules) ⋙ onOpenDerived U
  let i := DerivedCategory.Plus.ι (C := X.Modules) ⋙ onOpenDerived U
  let v := (oppositeTranspose k).map j
  let q := i.map e.hom
  let ε := ((-s) * r + (-s) * ((-s) - 1) / 2).negOnePow
  let eN := (Q.mapIso (α.app N)).toLinearEquiv
  let y := eN.symm x
  have hy : Q.map (α.hom.app N) y = x := eN.apply_symm_apply x
  let w := sectionShiftMap U (k.map F₀) r y
  have hn : sectionShiftMap U (k.map F) r (Q.map (α.hom.app N) y) =
      L.map (α.hom.app G) w :=
    congrArg (fun f => f y) (sectionShiftMap_naturality α.hom U k r)
  have hn' : sectionShiftMap U (k.map F) r x = L.map (α.hom.app G) w :=
    (congrArg (fun z => sectionShiftMap U (k.map F) r z) hy).symm.trans hn
  let C := linearComparison h E D U G.unop M (s + r)
  let p := linearComparison h E D U N.unop M₀ r y
  have hpost : C (L.map (α.hom.app G) w) = linearComparison h E D U G.unop M₀ (s + r) w ≫ q⟦s + r⟧' :=
    comparison_post h E D U G.unop e.hom (s + r) w
  have hpost' : linearComparison h E D U N.unop M r x = p ≫ q⟦r⟧' :=
    (congrArg (linearComparison h E D U N.unop M r) hy).symm.trans
      (comparison_post h E D U N.unop e.hom r y)
  have hp : linearComparison h E D U G.unop M₀ (s + r) w = ε • v.comp p (add_comm r s) :=
    comparisonLeft_of_representativeCoefficient h E T' U I k r y
  change C (sectionShiftMap U (k.map F) r x) =
    ε • ShiftedHom.comp v (linearComparison h E D U N.unop M r x) (add_comm r s)
  calc
    _ = C (L.map (α.hom.app G) w) := congrArg C hn'
    _ = linearComparison h E D U G.unop M₀ (s + r) w ≫ q⟦s + r⟧' := hpost
    _ = (ε • v.comp p (add_comm r s)) ≫ q⟦s + r⟧' := congrArg (fun f => f ≫ q⟦s + r⟧') hp
    _ = ε • (v.comp p (add_comm r s) ≫ q⟦s + r⟧') := Linear.units_smul_comp _ _ _
    _ = ε • v.comp (p ≫ q⟦r⟧') (add_comm r s) :=
      congrArg (fun f => ε • f) (shiftedComp_post v p q (add_comm r s)).symm
    _ = _ := congrArg (fun f => ε • v.comp f (add_comm r s)) hpost'.symm

private lemma shiftedMap_identity {C D : Type*} [Category* C] [Category* D]
    [HasShift C ℤ] [HasShift D ℤ] (F : C ⥤ D) [F.CommShift ℤ] (K : C) (s : ℤ) :
    ShiftedHom.map (show ShiftedHom (K⟦s⟧) K s from 𝟙 _) F = (F.commShiftIso s).hom.app K := by
  unfold ShiftedHom.map
  rw [F.map_id, Category.id_comp]

private lemma map_oppositeTranspose_identity {C D : Type*} [Category* C] [Category* D]
    [HasShift C ℤ] [HasShift D ℤ] (F : C ⥤ D) [F.CommShift ℤ] (K : C) (s : ℤ) :
    ShiftedHom.map (oppositeTranspose (show ShiftedHom ((op K)⟦s⟧) (op K) s from 𝟙 _)) F =
      (shiftFunctorCompIsoId D (-s) s (by omega)).inv.app (F.obj K) ≫
        ((F.commShiftIso (-s)).inv.app K)⟦s⟧' := by
  rw [oppositeTranspose_id]
  unfold ShiftedHom.map
  change F.map ((shiftFunctorCompIsoId C (-s) s (by omega)).inv.app K) ≫
    (F.commShiftIso s).hom.app (K⟦-s⟧) = _
  rw [F.map_shiftFunctorCompIsoId_inv_app]
  simp only [Category.assoc, Iso.inv_hom_id_app]
  erw [Category.comp_id]

private def comparisonData (h : flasqueHomType.{u}) (E : ShiftedMorphisms.{u})
    {H : InternalMaps.{u}} {S : SignedModel H} {D : LocalizedModel S} {sh : ShiftComparisons S}
    (T : TriangulatedComparisons D sh) : SectionsComparison D sh (normalizeShifts T) where
  linear := sectionsLinear
  scalarOnMaps := sectionsLinear_action
  comparison := linearComparison h E D
  naturality := linearComparison_naturality h E D
  computesOnModel := modelSectionMap_isIso h D
  onCocycle := linearComparison_onCocycle h E D
  baseIso := baseHypercohomologyIso
  shiftSecond := by
    intro X U G M s r x
    let F := D.second G
    letI := (normalizeShifts T).secondShift G
    let j := DerivedCategory.Plus.ι (C := X.Modules) ⋙ onOpenDerived U
    have hh := comparisonRight_forShiftedMap h E T U G
      (show ShiftedHom (M⟦s⟧) M s from 𝟙 _) r x
    dsimp only at hh ⊢
    rw [shiftedMap_identity F, shiftedMap_identity j, sectionShiftMap_formula,
      ShiftedHom.comp, shiftFunctorAdd'_eq_shiftFunctorAdd] at hh
    rw [ModuleCat.comp_apply, Functor.commShiftIso_comp_hom_app] at hh
    exact hh
  shiftFirst := by
    intro X U G M s r F G' e j₀ t b x
    letI := (normalizeShifts T).firstShift M
    let j := DerivedCategory.Bounded.ι (C := X.Modules) ⋙ onOpenDerived U
    have hh := comparisonLeft_forShiftedMap h E T U M
      (show ShiftedHom ((op G)⟦s⟧) (op G) s from 𝟙 _) r x
    dsimp only at hh ⊢
    rw [shiftedMap_identity F, map_oppositeTranspose_identity j, sectionShiftMap_formula,
      ShiftedHom.comp, Functor.commShiftIso_comp_inv_app, ModuleCat.comp_apply] at hh
    simp only [Category.assoc, ← Functor.map_comp_assoc] at hh
    have hb : b.inv = (t.commShiftIso (-s)).inv.app (j₀.obj G) ≫
        t.map ((j₀.commShiftIso (-s)).inv.app G) := rfl
    rw [hb, Category.assoc]
    exact hh

end ShiftTransport

theorem scalarAction : scalarActionType.{u} :=
  scalarAction_conditional

theorem derivedUnit : derivedUnitType.{u} :=
  derivedUnit_conditional Cochains.flasqueHom

theorem baseChange : baseChangeType.{u} :=
  baseChange_conditional

theorem representativeComparison : representativeComparisonType.{u} :=
  representativeComparison_conditional Cochains.flasqueHom Localization.shiftedMorphisms

/-- The section comparison on the localized signed sheaf Hom, with both shifts
on the same bifunctor. -/
theorem construction : Specs.SchemeFoundations.DerivedSheafHomComparison.constructionType.{u} := by
  intro H S D sh hT
  obtain ⟨T⟩ := hT
  obtain ⟨E⟩ := Localization.shiftedMorphisms.{u}
  exact ⟨⟨normalizeShifts T, comparisonData Cochains.flasqueHom E T⟩⟩

end SchemeFoundations.DerivedSheafHom.Comparison

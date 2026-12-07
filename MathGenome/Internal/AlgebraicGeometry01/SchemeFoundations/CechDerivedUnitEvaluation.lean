import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CechDerivedUnitEvaluation

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite HomologicalComplex
open LinearAlgebraicGroups.Specs.OrderedCechComparison
open Specs.SchemeFoundations.AffineCoverCohomology
open Specs.SchemeFoundations.DerivedSchemeSections
open Specs.SchemeFoundations.OrderedCechSource
open Specs.SchemeFoundations.OrderedCechRoofComparison
open Specs.SchemeFoundations.CechEvaluationComposition
open _root_.SchemeFoundations.LineBundleSpecs
open AdvancedHomologicalAlgebra.CechToCohomology
  (plusStalk natResolutionPlus natResolutionPlusι intUnit_isIso
    intComputationDerivedIso natRightDerivedIso natRightDerivedIso_computation
    natComputationIso mapExtendIso mapExtendIso_hom_f)
open scoped AlgebraicGeometry

universe u

namespace SchemeFoundations.CechDerivedUnitEvaluation

attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option backward.defeqAttrib.useBackward true
set_option linter.style.haveILetI false

open Specs.SchemeFoundations.CechDerivedUnitEvaluation
  (S sectionsOver derivedSheafSections scalarStalk HScalar scalarSection scalarOne liftClass
    sheafCohomologyComparisonType scalarUnitType sectionClassType evaluateType)

variable {A : CommRingCat.{u}} {X : Scheme.{u}}

abbrev sheafCohomologyComparison (p : X ⟶ Spec A) (a : ℕ) :
    derivedSheafSections p ⋙ HScalar A (a : ℤ) ≅ baseCohomologyValue p ⊤ a :=
  Specs.SchemeFoundations.CechDerivedUnitEvaluation.sheafCohomologyComparison p a

abbrev scalarUnit (p : X ⟶ Spec A) :
    scalarStalk A ⟶ (derivedSheafSections p).obj (unit X) :=
  Specs.SchemeFoundations.CechDerivedUnitEvaluation.scalarUnit p

abbrev sectionClass (p : X ⟶ Spec A) {M N : X.Modules} {a : ℤ}
    (x : ShiftedHom (inDerived M) (inDerived N) a) :
    ShiftedHom ((derivedSheafSections p).obj M) ((derivedSheafSections p).obj N) a :=
  Specs.SchemeFoundations.CechDerivedUnitEvaluation.sectionClass p x

abbrev evaluate (p : X ⟶ Spec A) {F : X.Modules} {a : ℤ}
    (x : ShiftedHom (inDerived (unit X)) (inDerived F) a) :
    (HScalar A a).obj ((derivedSheafSections p).obj F) :=
  Specs.SchemeFoundations.CechDerivedUnitEvaluation.evaluate p x

theorem sectionsOver_eq (p : X ⟶ Spec A) :
    sectionsOver p = derivedBaseSectionsValue p ⊤ ⋙ DerivedCategory.Plus.ι := by
  have h : (S p).rightDerivedFunctorPlus = derivedBaseSectionsValue p ⊤ := by
    unfold derivedBaseSectionsValue
    congr 1
    exact sectionsFunctor_eq p
  exact congrArg (· ⋙ DerivedCategory.Plus.ι) h

@[simp]
theorem liftClass_map {M N : X.Modules} {a : ℤ}
    (x : ShiftedHom (inDerived M) (inDerived N) a) :
    ShiftedHom.map (liftClass x) DerivedCategory.Plus.ι = x := by
  unfold liftClass ShiftedHom.map
  rw [Functor.map_preimage, Category.assoc, Iso.inv_hom_id_app]
  exact Category.comp_id x

private lemma shiftedMap_injective {C : Type*} [Category* C] [Abelian C]
    {P T : DerivedCategory.Plus C} {a : ℤ} {f g : ShiftedHom P T a}
    (h : f.map DerivedCategory.Plus.ι = g.map DerivedCategory.Plus.ι) : f = g :=
  DerivedCategory.Plus.ι.map_injective ((cancel_mono
    ((DerivedCategory.Plus.ι.commShiftIso a).hom.app T)).1 h)

private def complexShiftInPlus {C : Type*} [Category* C] [Abelian C]
    {K L : CochainComplex.Plus C} {n : ℤ} (f : ShiftedHom K.obj L.obj n) :
    ShiftedHom K L n :=
  ObjectProperty.homMk (f ≫ ((CochainComplex.Plus.ι C).commShiftIso n).inv.app L)

private lemma complexShiftInPlus_map {C : Type*} [Category* C] [Abelian C]
    {K L : CochainComplex.Plus C} {n : ℤ} (f : ShiftedHom K.obj L.obj n) :
    (complexShiftInPlus f).map (CochainComplex.Plus.ι C) = f := by
  change (f ≫ ((CochainComplex.Plus.ι C).commShiftIso n).inv.app L) ≫
    ((CochainComplex.Plus.ι C).commShiftIso n).hom.app L = f
  simp [Category.assoc]

private lemma shiftedMap_Qplus {C : Type*} [Category* C] [Abelian C]
    {K L : CochainComplex.Plus C} {n : ℤ} (f : ShiftedHom K L n) :
    (f.map DerivedCategory.Plus.Q).map DerivedCategory.Plus.ι =
      (f.map (CochainComplex.Plus.ι C)).map DerivedCategory.Q := by
  rw [← ShiftedHom.comp_map, ← ShiftedHom.comp_map]
  have h := ShiftedHom.map_naturality_1 f (DerivedCategory.Plus.QCompιIso C)
  simp only [ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀] at h
  have e : (DerivedCategory.Plus.QCompιIso C).hom.app L = 𝟙 (DerivedCategory.Q.obj L.obj) := rfl
  have e' : (DerivedCategory.Plus.QCompιIso C).inv.app K = 𝟙 (DerivedCategory.Q.obj K.obj) := rfl
  rw [e, e'] at h
  erw [(shiftFunctor (DerivedCategory C) n).map_id (DerivedCategory.Q.obj L.obj),
    Category.comp_id, Category.id_comp] at h
  exact h

private lemma shiftedMap_complexPlus {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] (T : C ⥤ D) [T.Additive]
    {K L : CochainComplex.Plus C} {n : ℤ} (f : ShiftedHom K L n) :
    (f.map T.mapCochainComplexPlus).map (CochainComplex.Plus.ι D) =
      (f.map (CochainComplex.Plus.ι C)).map (T.mapHomologicalComplex (.up ℤ)) := by
  rw [← ShiftedHom.comp_map, ← ShiftedHom.comp_map]
  simpa [Functor.mapCochainComplexPlusCompι, ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀]
    using ShiftedHom.map_naturality_1 f T.mapCochainComplexPlusCompι

private lemma stalkLocalization_hom_id {B : Type*} [Category* B] [Abelian B] (M : B) :
    (stalkLocalization B).hom.app M = 𝟙 _ := by
  apply DerivedCategory.Plus.ι.map_injective
  change DerivedCategory.Plus.ι.map ((DerivedCategory.Plus.ι (C := B)).preimage
    (X := (DerivedCategory.Plus.singleFunctor B 0).obj M)
    (Y := DerivedCategory.Plus.Q.obj ((stalkComplex B).obj M))
    ((DerivedCategory.singleFunctorIsoCompQ B 0).hom.app M)) = _
  rw [Functor.map_preimage]
  rfl

private lemma stalkLocalization_inv_id {B : Type*} [Category* B] [Abelian B] (M : B) :
    (stalkLocalization B).inv.app M = 𝟙 _ := by
  apply (cancel_epi ((stalkLocalization B).hom.app M)).1
  erw [Iso.hom_inv_id_app, stalkLocalization_hom_id, Category.comp_id]

private lemma unitOnStalk_map {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [EnoughInjectives C] (T : C ⥤ D) [T.Additive] (P : C) :
    DerivedCategory.Plus.ι.map ((unitOnStalk T).app P) =
      DerivedCategory.Q.map ((singleMapHomologicalComplex T (.up ℤ) 0).inv.app P) ≫
        DerivedCategory.Plus.ι.map (T.rightDerivedFunctorPlusUnit.app (plusStalk P)) := by
  have hm : DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map ((mappedStalk T).hom.app P)) =
      DerivedCategory.Q.map ((singleMapHomologicalComplex T (.up ℤ) 0).inv.app P) := by
    change DerivedCategory.Q.map ((CochainComplex.Plus.ι D).map
      ((CochainComplex.Plus.ι D).preimage
        (X := (stalkComplex D).obj (T.obj P))
        (Y := T.mapCochainComplexPlus.obj ((stalkComplex C).obj P))
        ((T.mapCochainComplexSingleFunctor 0).inv.app P))) = _
    rw [Functor.map_preimage]
    rfl
  simp only [unitOnStalk, NatTrans.comp_app, Functor.associator_hom_app,
    Functor.associator_inv_app, isoWhiskerLeft_hom, whiskerLeft_app, whiskerRight_app,
    Functor.map_comp, stalkLocalization_hom_id, stalkLocalization_inv_id,
    hm]
  erw [T.rightDerivedFunctorPlus.map_id, DerivedCategory.Plus.ι.map_id,
    DerivedCategory.Plus.ι.map_id, Category.comp_id, Category.id_comp]
  erw [Category.id_comp, Category.id_comp]
  rfl

private lemma sections_map_g {F G : X.Modules} (g : F ⟶ G) :
    DerivedCategory.Plus.ι.map ((DerivedCategory.Plus.singleFunctor X.Modules 0).map g) =
      DerivedCategory.Q.map ((CochainComplex.singleFunctor X.Modules 0).map g) := rfl

theorem evaluate_natural :
    Specs.SchemeFoundations.CechDerivedUnitEvaluation.evaluate_naturalType.{u} := by
  intro A X p F G g n x
  let d := (DerivedCategory.Plus.singleFunctor X.Modules 0).map g
  have hl : liftClass (x ≫ (shiftFunctor _ (n : ℤ)).map
      (DerivedCategory.Q.map ((CochainComplex.singleFunctor X.Modules 0).map g))) =
      (liftClass x).comp (ShiftedHom.mk₀ 0 rfl d) (zero_add _) := by
    apply shiftedMap_injective
    rw [liftClass_map, ShiftedHom.map_comp, liftClass_map, ShiftedHom.map_mk₀,
      ShiftedHom.comp_mk₀, sections_map_g]
  have h := (sheafCohomologyComparison p n).hom.naturality g
  have he : sectionClass p (x ≫ (shiftFunctor _ (n : ℤ)).map
      (DerivedCategory.Q.map ((CochainComplex.singleFunctor X.Modules 0).map g))) =
      sectionClass p x ≫ (shiftFunctor _ (n : ℤ)).map ((sectionsOver p).map d) := by
    change ShiftedHom.map (liftClass _) (sectionsOver p) = _
    rw [hl, ShiftedHom.map_comp, ShiftedHom.map_mk₀, ShiftedHom.comp_mk₀]
    rfl
  change (sheafCohomologyComparison p n).hom.app G
    (((HScalar A 0).shiftMap (sectionClass p _) 0 (n : ℤ) (add_zero _))
      ((HScalar A 0).map (scalarUnit p) (scalarOne A))) = _
  rw [he, Functor.shiftMap_comp, ModuleCat.comp_apply]
  exact congr($(h) (evaluate p x))

private abbrev SectionInt (p : X ⟶ Spec A) {F : X.Modules} (I : InjectiveResolution F) :=
  ((S p).mapHomologicalComplex (.up ℤ)).obj I.cochainComplex

private def resolutionIso (p : X ⟶ Spec A) {F : X.Modules} (I : InjectiveResolution F) :
    (derivedSheafSections p).obj F ≅ DerivedCategory.Q.obj (SectionInt p I) :=
  DerivedCategory.Plus.ι.mapIso
    (intComputationDerivedIso (S p) F (natResolutionPlus I) (natResolutionPlusι I)
      (by exact inferInstanceAs (QuasiIso I.ι')) (fun n => by dsimp [natResolutionPlus]; infer_instance))

private def sectionChain (p : X ⟶ Spec A) {F : X.Modules} {a : ℤ}
    (I : InjectiveResolution F)
    (f : ShiftedHom (single (unit X)) I.cochainComplex a) :
    ShiftedHom ((CochainComplex.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A))
      (SectionInt p I) a :=
  (CochainComplex.singleFunctor (ModuleCat.{u} A) 0).map (scalarSection p) ≫
    (singleMapHomologicalComplex (S p) (.up ℤ) 0).inv.app (unit X) ≫
    f.map ((S p).mapHomologicalComplex (.up ℤ))

/-- After changing to the target injective resolution, derived sections of the
class composed with the scalar unit are represented by the termwise sections map. -/
private lemma sectionClass_on_resolution (p : X ⟶ Spec A) {F : X.Modules}
    (I : InjectiveResolution F) {a : ℤ}
    (x : ShiftedHom (inDerived (unit X)) (inDerived F) a)
    (f : ShiftedHom (single (unit X)) I.cochainComplex a)
    (hf : x ≫ (shiftFunctor _ a).map (DerivedCategory.Q.map I.ι') = f.map DerivedCategory.Q) :
    scalarUnit p ≫ sectionClass p x ≫ (shiftFunctor _ a).map (resolutionIso p I).hom =
      (sectionChain p I f).map DerivedCategory.Q := by
  let K := natResolutionPlus I
  let q := natResolutionPlusι I
  let U := unit X
  let P := plusStalk U
  let Q := DerivedCategory.Plus.Q (C := X.Modules)
  let QB := DerivedCategory.Plus.Q (C := ModuleCat.{u} A)
  let R := (S p).rightDerivedFunctorPlus
  let T := (S p).mapCochainComplexPlus
  let η := (S p).rightDerivedFunctorPlusUnit
  let Fι := DerivedCategory.Plus.ι (C := ModuleCat.{u} A)
  let g : ShiftedHom P K a := complexShiftInPlus f
  let θ := (intComputationDerivedIso (S p) F K q
    (by exact inferInstanceAs (QuasiIso I.ι')) (fun n => by dsimp [K, natResolutionPlus]; infer_instance)).hom
  have hq : DerivedCategory.Plus.ι.map (Q.map q) = DerivedCategory.Q.map I.ι' := rfl
  have h₁ : (liftClass x).comp (ShiftedHom.mk₀ 0 rfl (Q.map q)) (zero_add a) =
      g.map Q := by
    apply shiftedMap_injective
    rw [ShiftedHom.map_comp, ShiftedHom.map_mk₀, liftClass_map, ShiftedHom.comp_mk₀,
      hq, shiftedMap_Qplus, complexShiftInPlus_map]
    exact hf
  letI := intUnit_isIso (S p) K (fun n => by dsimp [K, natResolutionPlus]; infer_instance)
  have hθ : θ ≫ (S p).rightDerivedFunctorPlusUnit.app K = R.map (Q.map q) := by
    change (R.map (Q.map q) ≫ inv ((S p).rightDerivedFunctorPlusUnit.app K)) ≫
      (S p).rightDerivedFunctorPlusUnit.app K = _
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have h₂ : (ShiftedHom.map (liftClass x) R).comp
      (ShiftedHom.mk₀ 0 rfl (R.map (Q.map q))) (zero_add a) = (g.map Q).map R := by
    rw [← h₁, ShiftedHom.map_comp, ShiftedHom.map_mk₀]
  have h₃ := ShiftedHom.map_naturality g η
  rw [ShiftedHom.comp_map, ShiftedHom.comp_map] at h₃
  have h₄ := congrArg (fun h ↦ ShiftedHom.map h Fι) h₂
  rw [ShiftedHom.map_comp, ShiftedHom.map_mk₀, ShiftedHom.comp_mk₀] at h₄
  have h₅ := congrArg (fun h ↦ ShiftedHom.map h Fι) h₃
  rw [ShiftedHom.map_comp, ShiftedHom.map_comp, ShiftedHom.map_mk₀, ShiftedHom.map_mk₀,
    ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀] at h₅
  have hmodel : Fι.map θ = (resolutionIso p I).hom := rfl
  have hsection : ((liftClass x).map R).map Fι = sectionClass p x :=
    (ShiftedHom.comp_map _ _ _).symm
  have hg : (((g.map T).map QB).map Fι) = (f.map ((S p).mapHomologicalComplex (.up ℤ))).map
      DerivedCategory.Q := by
    rw [shiftedMap_Qplus, shiftedMap_complexPlus, complexShiftInPlus_map]
  rw [hsection] at h₄
  apply (cancel_mono ((shiftFunctor _ a).map (Fι.map ((S p).rightDerivedFunctorPlusUnit.app K)))).1
  rw [← hmodel, Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp, hθ]
  erw [h₄]
  change (((DerivedCategory.singleFunctor _ 0).map (scalarSection p)) ≫
    Fι.map ((unitOnStalk (S p)).app U)) ≫ _ = _
  rw [unitOnStalk_map]
  simp only [Category.assoc]
  erw [← h₅, hg]
  simp only [sectionChain, ShiftedHom.map, Functor.map_comp, Category.assoc]
  rfl

private abbrev ScalarComplex (A : CommRingCat.{u}) :=
  (CochainComplex.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A)

private def resolvedCycles (p : X ⟶ Spec A) {F : X.Modules} (I : InjectiveResolution F)
    (n : ℕ) (g : ShiftedHom (ScalarComplex A) (SectionInt p I) (n : ℤ)) :
    ModuleCat.of A A ⟶ (sectionComplex p I).cycles n :=
  let D : CochainComplex (ModuleCat.{u} A) ℤ := SectionInt p I
  let G := sectionComplex p I
  let m := (mapExtendIso (S p) I.cocomplex ComplexShape.embeddingUpNat).hom
  let d := (CochainComplex.shiftShortComplexFunctorIso (ModuleCat.{u} A)
    (n : ℤ) 0 (n : ℤ) (add_zero _)).hom.app D
  let hn := ComplexShape.embeddingUpNat_f n
  (singleObjCyclesSelfIso (.up ℤ) 0 (ModuleCat.of A A)).inv ≫
    cyclesMap g 0 ≫ ShortComplex.cyclesMap d ≫ cyclesMap m (n : ℤ) ≫
      (G.extendCyclesIso ComplexShape.embeddingUpNat hn).hom

private lemma resolvedCycles_i (p : X ⟶ Spec A) {F : X.Modules} (I : InjectiveResolution F)
    (n : ℕ) (f : ShiftedHom (single (unit X)) I.cochainComplex (n : ℤ)) :
    resolvedCycles p I n (sectionChain p I f) ≫ (sectionComplex p I).iCycles n =
      scalarSection p ≫ (S p).map
        ((singleObjXSelf (.up ℤ) 0 (unit X)).inv ≫ f.f 0 ≫
          (I.cochainComplex.shiftFunctorObjXIso (n : ℤ) 0 (n : ℤ) (zero_add _).symm).hom ≫
          (I.cochainComplexXIso (n : ℤ) n rfl).hom) := by
  simp only [resolvedCycles, Category.assoc, extendCyclesIso_hom_iCycles,
    cyclesMap_i_assoc]
  let D : CochainComplex (ModuleCat.{u} A) ℤ := SectionInt p I
  let d := (CochainComplex.shiftShortComplexFunctorIso (ModuleCat.{u} A)
    (n : ℤ) 0 (n : ℤ) (add_zero _)).hom.app D
  have hd : ShortComplex.cyclesMap d ≫ D.iCycles (n : ℤ) =
      (D⟦(n : ℤ)⟧).iCycles 0 ≫ d.τ₂ := ShortComplex.cyclesMap_i d
  have hd₂ : d.τ₂ =
      (D.shiftFunctorObjXIso (n : ℤ) 0 (n : ℤ) (zero_add _).symm).hom := rfl
  erw [reassoc_of% hd, cyclesMap_i_assoc, singleObjCyclesSelfIso_inv_iCycles_assoc, hd₂,
    mapExtendIso_hom_f (S p) I.cocomplex ComplexShape.embeddingUpNat
      (ComplexShape.embeddingUpNat_f n)]
  simp only [sectionChain, ShiftedHom.map, comp_f,
    singleMapHomologicalComplex_inv_app_self, Functor.mapHomologicalComplex_map_f,
    Functor.mapHomologicalComplex_commShiftIso_hom_app_f, Category.assoc, Functor.map_comp]
  simp [CochainComplex.shiftFunctorObjXIso, HomologicalComplex.XIsoOfEq, eqToHom_map,
    InjectiveResolution.cochainComplexXIso, InjectiveResolution.cochainComplex]
  erw [single_map_f_self (.up ℤ) 0 (scalarSection p)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

private lemma resolvedCycles_π (p : X ⟶ Spec A) {F : X.Modules} (I : InjectiveResolution F)
    (n : ℕ) (g : ShiftedHom (ScalarComplex A) (SectionInt p I) (n : ℤ)) :
    resolvedCycles p I n g ≫ (sectionComplex p I).homologyπ n =
      (singleObjHomologySelfIso (.up ℤ) 0 (ModuleCat.of A A)).inv ≫
        (HomologicalComplex.homologyFunctor (ModuleCat.{u} A) (.up ℤ) 0).shiftMap
          g 0 (n : ℤ) (add_zero _) ≫
        homologyMap (mapExtendIso (S p) I.cocomplex ComplexShape.embeddingUpNat).hom (n : ℤ) ≫
        ((sectionComplex p I).extendHomologyIso ComplexShape.embeddingUpNat
          (rfl : ComplexShape.embeddingUpNat.f n = (n : ℤ))).hom := by
  let D : CochainComplex (ModuleCat.{u} A) ℤ := SectionInt p I
  let G := sectionComplex p I
  let d := (CochainComplex.shiftShortComplexFunctorIso (ModuleCat.{u} A)
    (n : ℤ) 0 (n : ℤ) (add_zero _)).hom.app D
  let m := (mapExtendIso (S p) I.cocomplex ComplexShape.embeddingUpNat).hom
  have hd : ShortComplex.cyclesMap d ≫ D.homologyπ (n : ℤ) =
      (D⟦(n : ℤ)⟧).homologyπ 0 ≫ ShortComplex.homologyMap d :=
    (ShortComplex.homologyπ_naturality d).symm
  change ((singleObjCyclesSelfIso (.up ℤ) 0 (ModuleCat.of A A)).inv ≫
      cyclesMap g 0 ≫ ShortComplex.cyclesMap d ≫ cyclesMap m (n : ℤ) ≫
      (G.extendCyclesIso ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f n)).hom) ≫
      G.homologyπ n = _
  simp only [Category.assoc]
  have hm := homologyπ_naturality m (n : ℤ)
  have hg := homologyπ_naturality g (0 : ℤ)
  erw [← homologyπ_extendHomologyIso_hom, ← reassoc_of% hm,
    reassoc_of% hd, ← reassoc_of% hg, singleObjCyclesSelfIso_inv_homologyπ_assoc]

private lemma evaluation_on_resolution (p : X ⟶ Spec A) {F : X.Modules}
    (I : InjectiveResolution F) (n : ℕ)
    (x : ShiftedHom (inDerived (unit X)) (inDerived F) (n : ℤ))
    (f : ShiftedHom (single (unit X)) I.cochainComplex (n : ℤ))
    (hf : x ≫ (shiftFunctor _ (n : ℤ)).map (DerivedCategory.Q.map I.ι') = f.map DerivedCategory.Q) :
    (natComputationIso (S p) F I n).hom (evaluate p x) =
      (sectionComplex p I).homologyπ n (resolvedCycles p I n (sectionChain p I f) 1) := by
  let B := ModuleCat.{u} A
  let K := ScalarComplex A
  let L := SectionInt p I
  let g := sectionChain p I f
  let H₀ := HScalar A 0
  let Hₙ := HScalar A (n : ℤ)
  let β₀ := DerivedCategory.homologyFunctorFactors B 0
  let βₙ := DerivedCategory.homologyFunctorFactors B (n : ℤ)
  let e := ((sectionComplex p I).extendHomologyIso ComplexShape.embeddingUpNat
    (rfl : ComplexShape.embeddingUpNat.f n = (n : ℤ)))
  let m := homologyMap (mapExtendIso (S p) I.cocomplex ComplexShape.embeddingUpNat).hom (n : ℤ)
  have hs : scalarOne A = β₀.inv.app K
      ((singleObjHomologySelfIso (.up ℤ) 0 (ModuleCat.of A A)).inv (1 : A)) := by
    simp [scalarOne, DerivedCategory.singleFunctorCompHomologyFunctorIso,
      DerivedCategory.singleFunctorsPostcompQIso, HomologicalComplex.homologyFunctorSingleIso]
    rfl
  have h := DerivedCategory.shiftMap_homologyFunctor_map_Q g 0 (n : ℤ) (add_zero _)
  have hc :
      H₀.map (scalarUnit p) ≫
        H₀.shiftMap (sectionClass p x) 0 (n : ℤ) (add_zero _) ≫
          Hₙ.map (resolutionIso p I).hom =
      H₀.shiftMap (g.map DerivedCategory.Q) 0 (n : ℤ) (add_zero _) := by
    have hpost := H₀.shiftMap_comp (sectionClass p x) (resolutionIso p I).hom
      0 (n : ℤ) (add_zero _)
    have hpre := H₀.shiftMap_comp' (scalarUnit p)
      (sectionClass p x ≫ (shiftFunctor _ (n : ℤ)).map (resolutionIso p I).hom)
      0 (n : ℤ) (add_zero _)
    erw [← hpost, ← hpre, sectionClass_on_resolution p I x f hf]
  have hcomp : (natComputationIso (S p) F I n).hom =
      Hₙ.map (resolutionIso p I).hom ≫ βₙ.hom.app L ≫ m ≫ e.hom := rfl
  rw [hcomp]
  change (H₀.map (scalarUnit p) ≫ H₀.shiftMap (sectionClass p x) 0 (n : ℤ) (add_zero _) ≫
    Hₙ.map (resolutionIso p I).hom ≫ βₙ.hom.app L ≫ m ≫ e.hom) (scalarOne A) = _
  have hc' := reassoc_of% hc
  erw [hc', h]
  simp only [Category.assoc]
  rw [hs]
  have hπ := resolvedCycles_π p I n g
  have hβ : β₀.inv.app K ≫ β₀.hom.app K = 𝟙 _ := Iso.inv_hom_id_app β₀ K
  simp only [ModuleCat.comp_apply] at hβ ⊢
  have hl (v : (HomologicalComplex.homologyFunctor B (.up ℤ) 0).obj K) :
      β₀.hom.app K (β₀.inv.app K v) = v := congr($(hβ) v)
  have hβn (v : (HomologicalComplex.homologyFunctor B (.up ℤ) (n : ℤ)).obj L) :
      βₙ.hom.app L (βₙ.inv.app L v) = v :=
    congr($(Iso.inv_hom_id_app βₙ L) v)
  erw [hl, hβn]
  exact congr($(hπ.symm) (1 : A))

private lemma scalarSection_one (p : X ⟶ Spec A) :
    scalarSection p (1 : A) = (1 : Γ(X, ⊤)) := by
  change (1 : A) • (show (S p).obj (unit X) from (1 : Γ(X, ⊤))) = _
  exact one_smul A _

private lemma comparison_on_resolution (p : X ⟶ Spec A) {F : X.Modules}
    (I : InjectiveResolution F) (n : ℕ) :
    (sheafCohomologyComparison p n).hom.app F =
      (natComputationIso (S p) F I n).hom ≫ (I.isoRightDerivedObj (C := (Over.mk p).left.Modules) (S p) n).inv ≫
        (sectionCohomologyIso p n).hom.app F := by
  change (natRightDerivedIso (S p) n).hom.app F ≫
    (sectionCohomologyIso p n).hom.app F = _
  rw [← natRightDerivedIso_computation (S p) F I n]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

theorem evaluateCanonical :
    Specs.SchemeFoundations.CechDerivedUnitEvaluation.evaluateCanonicalType.{u} := by
  intro A X J _ p U F I L e c hL hc n z
  let G := sectionComplex p I
  let b := (sectionCohomologyIso p n).hom.app F
  let x := c n ((e n).hom z)
  obtain ⟨w, hw⟩ := (ModuleCat.epi_iff_surjective (G.homologyπ n)).mp inferInstance
    ((I.isoRightDerivedObj (C := (Over.mk p).left.Modules) (S p) n).hom
      ((sectionCohomologyIso p n).inv.app F z))
  have hz : (I.isoRightDerivedObj (C := (Over.mk p).left.Modules) (S p) n).hom
      ((sectionCohomologyIso p n).inv.app F z) = G.homologyπ n w := by
    exact hw.symm
  have hz' : b ((I.isoRightDerivedObj (C := (Over.mk p).left.Modules) (S p) n).inv (G.homologyπ n w)) = z := by
    rw [← hz]
    simp [b]
  -- Transport the numerator and its augmentation together to the embedding
  -- used by Mathlib's injective resolution.
  let Represents (B : (ComplexShape.up ℕ).Embedding (.up ℤ))
      (hB : ∀ k : ℕ, B.f k = (k : ℤ)) : Prop :=
    ∃ f : ShiftedHom (single (unit X)) (I.cocomplex.extend B) (n : ℤ),
      restrictMap ((singleObjXSelf (.up ℤ) 0 (unit X)).inv ≫ f.f 0 ≫
        (CochainComplex.shiftFunctorObjXIso (I.cocomplex.extend B) (n : ℤ) 0 (n : ℤ)
          (zero_add _).symm).hom ≫ (I.cocomplex.extendXIso B (hB n)).hom) ⊤ =
        (L (I.cocomplex.X n)).toLocal ⊤ (G.iCycles n w) ∧
      c n ((e n).hom (b ((I.isoRightDerivedObj (C := (Over.mk p).left.Modules) (S p) n).inv
        (G.homologyπ n w)))) ≫
        (shiftFunctor _ (n : ℤ)).map (DerivedCategory.Q.map
          ((extendSingleIso B F 0 0 (hB 0)).inv ≫ extendMap I.ι B)) =
        f.map DerivedCategory.Q
  have hB : intEmbedding = ComplexShape.embeddingUpNat := by
    unfold intEmbedding ComplexShape.embeddingUpIntGE ComplexShape.embeddingUpNat
    congr 1
    funext k
    exact zero_add _
  have hrep : ∀ hj, Represents intEmbedding hj := fun _ => hc n w
  rw [hB] at hrep
  obtain ⟨f, hcomponent, hf⟩ := hrep ComplexShape.embeddingUpNat_f
  rw [hz'] at hf
  have hout := evaluation_on_resolution p I n x f hf
  have hv := congr($(resolvedCycles_i p I n f) (1 : A))
  have hlocal := congrArg
    (fun g : HomOn (unit X) (I.cocomplex.X n) ⊤ =>
      g.val.apply (Over.mk (𝟙 (⊤ : X.Opens))) (1 : Γ(X, ⊤))) hcomponent
  have hw' : resolvedCycles p I n (sectionChain p I f) 1 = w := by
    apply (ModuleCat.mono_iff_injective (G.iCycles n)).mp inferInstance
    let q : unit X ⟶ I.cocomplex.X n :=
      (singleObjXSelf (.up ℤ) 0 (unit X)).inv ≫ f.f 0 ≫
        (I.cochainComplex.shiftFunctorObjXIso (n : ℤ) 0 (n : ℤ) (zero_add _).symm).hom ≫
        (I.cochainComplexXIso (n : ℤ) n rfl).hom
    have hu := congrArg (fun y => (S p).map q y) (scalarSection_one p)
    exact hv.trans (hu.trans (hlocal.trans (hL (I.cocomplex.X n) ⊤ (G.iCycles n w))))
  change (sheafCohomologyComparison p n).hom.app F (evaluate p x) = z
  rw [comparison_on_resolution p I n]
  simp only [ModuleCat.comp_apply]
  exact (congrArg (fun y => b ((I.isoRightDerivedObj
    (C := (Over.mk p).left.Modules) (S p) n).inv y))
    (hout.trans (congrArg (fun y => G.homologyπ n y) hw'))).trans hz'

theorem evaluatePairing :
    Specs.SchemeFoundations.CechDerivedUnitEvaluation.evaluatePairingType.{u} := by
  intro A X J _ p U e E W hW P n
  obtain ⟨S₁, _, hS₁, hα⟩ := P.alpha_canonical
  obtain ⟨S₂, _, hS₂, hγ⟩ := P.gamma_canonical
  exact ⟨evaluateCanonical p U (injectiveResolution E) S₁ _ P.alpha hS₁ (hα _) n,
    evaluateCanonical p U (injectiveResolution W) S₂ _ P.gamma hS₂ (hγ _) n⟩

private lemma sectionClass_zero_id (p : X ⟶ Spec A) (F : X.Modules) :
    sectionClass p (ShiftedHom.mk₀ 0 rfl (𝟙 (inDerived F))) =
      ShiftedHom.mk₀ 0 rfl (𝟙 ((derivedSheafSections p).obj F)) := by
  let P := (DerivedCategory.Plus.singleFunctor X.Modules 0).obj F
  have hl : liftClass (ShiftedHom.mk₀ 0 rfl (𝟙 (inDerived F))) =
      ShiftedHom.mk₀ 0 rfl (𝟙 P) := by
    apply shiftedMap_injective
    rw [liftClass_map, ShiftedHom.map_mk₀]
    erw [DerivedCategory.Plus.ι.map_id]
    rfl
  change (liftClass _).map (sectionsOver p) = _
  rw [hl, ShiftedHom.map_mk₀]
  erw [(sectionsOver p).map_id]
  rfl

private lemma evaluate_zero_id (p : X ⟶ Spec A) :
    evaluate p (ShiftedHom.mk₀ 0 rfl (𝟙 (inDerived (unit X)))) =
      (HScalar A 0).map (scalarUnit p) (scalarOne A) := by
  change ((HScalar A 0).shiftMap (sectionClass p _) 0 0 (add_zero 0)) _ = _
  rw [sectionClass_zero_id]
  have h : (HScalar A 0).shiftMap
      (ShiftedHom.mk₀ (0 : ℤ) rfl (𝟙 ((derivedSheafSections p).obj (unit X))))
        0 0 (add_zero 0) = 𝟙 _ := by
    rw [Functor.shiftMap, Functor.shiftIso_zero_hom_app, ← Functor.map_comp,
      ShiftedHom.mk₀, Category.id_comp]
    simp only [CategoryTheory.shiftFunctorZero', eqToIso_refl, Iso.refl_trans,
      Iso.inv_hom_id_app]
    exact ((HScalar A 0).shift (0 : ℤ)).map_id _
  rw [h]
  rfl

private lemma shiftedAugment_component {F : X.Modules} (I : InjectiveResolution F) :
    (singleObjXSelf (.up ℤ) 0 F).inv ≫ (ShiftedHom.mk₀ (0 : ℤ) rfl I.ι').f 0 ≫
      (I.cochainComplex.shiftFunctorObjXIso 0 0 0 (by simp)).hom ≫
        (I.cochainComplexXIso 0 0 rfl).hom = I.ι.f 0 := by
  have h : (ShiftedHom.mk₀ (0 : ℤ) rfl I.ι').f 0 = I.ι'.f 0 := by
    have h' : (ShiftedHom.mk₀ (0 : ℤ) rfl I.ι').f 0 = I.ι'.f 0 ≫ 𝟙 _ := by
      rw [ShiftedHom.mk₀, comp_f]
      congr 1
    exact h'.trans (Category.comp_id _)
  have hz : (I.cochainComplex.shiftFunctorObjXIso 0 0 0 (by simp)).hom =
      𝟙 (I.cochainComplex.X 0) := rfl
  have h' : (ShiftedHom.mk₀ (0 : ℤ) rfl I.ι').f 0 ≫
      (I.cochainComplex.shiftFunctorObjXIso 0 0 0 (by simp)).hom = I.ι'.f 0 := by
    erw [h, hz, Category.comp_id]
  let a := (singleObjXSelf (.up ℤ) 0 F).inv
  let b := (I.cochainComplexXIso 0 0 rfl).hom
  calc
    _ = a ≫ ((ShiftedHom.mk₀ (0 : ℤ) rfl I.ι').f 0 ≫
        (I.cochainComplex.shiftFunctorObjXIso 0 0 0 (by simp)).hom) ≫ b := by
          simp only [Category.assoc, a, b]
    _ = a ≫ I.ι'.f 0 ≫ b := congrArg (fun k => a ≫ k ≫ b) h'
    _ = a ≫ (singleObjXSelf (.up ℤ) 0 F).hom ≫ I.ι.f 0 ≫
        (I.cochainComplexXIso 0 0 rfl).inv ≫ b :=
          congrArg (fun k => a ≫ k ≫ b) I.ι'_f_zero |>.trans (by simp only [Category.assoc])
    _ = I.ι.f 0 := by
      dsimp only [a, b]
      erw [Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]

/-- The derived scalar unit maps to the section 1 under the degree-zero comparison. -/
theorem scalarUnit_degreeZero :
    Specs.SchemeFoundations.CechDerivedUnitEvaluation.scalarUnit_degreeZeroType.{u} := by
  intro A X p
  let F := unit X
  let I : InjectiveResolution F := injectiveResolution F
  let x : ShiftedHom (inDerived F) (inDerived F) (0 : ℤ) := ShiftedHom.mk₀ 0 rfl (𝟙 _)
  let f : ShiftedHom (single F) I.cochainComplex (0 : ℤ) := ShiftedHom.mk₀ 0 rfl I.ι'
  have hf : x ≫ (shiftFunctor _ (0 : ℤ)).map (DerivedCategory.Q.map I.ι') =
      f.map DerivedCategory.Q := by
    rw [← ShiftedHom.comp_mk₀ x 0 rfl (DerivedCategory.Q.map I.ι')]
    change (ShiftedHom.mk₀ (0 : ℤ) rfl (𝟙 _)).comp
      (ShiftedHom.mk₀ 0 rfl (DerivedCategory.Q.map I.ι')) (zero_add 0) =
        (ShiftedHom.mk₀ (0 : ℤ) rfl I.ι').map DerivedCategory.Q
    rw [ShiftedHom.mk₀_id_comp, ShiftedHom.map_mk₀]
  have he : evaluate p x = (HScalar A 0).map (scalarUnit p) (scalarOne A) := evaluate_zero_id p
  have hev := evaluation_on_resolution p I 0 x f hf
  rw [he] at hev
  let G := sectionComplex p I
  have hcycles : resolvedCycles p I 0 (sectionChain p I f) =
      scalarSection p ≫ I.toRightDerivedZero' (C := (Over.mk p).left.Modules) (S p) := by
    apply (cancel_mono (G.iCycles 0)).1
    have hterm := shiftedAugment_component I
    change _ ≫ (sectionComplex p I).iCycles 0 = _ ≫ (sectionComplex p I).iCycles 0
    erw [resolvedCycles_i, hterm, Category.assoc,
      I.toRightDerivedZero'_comp_iCycles]
  rw [hcycles] at hev
  let v := (HScalar A 0).map (scalarUnit p) (scalarOne A)
  have hcomp : (natRightDerivedIso (S p) 0).hom.app F v =
      (S p).toRightDerivedZero.app F (1 : Γ(X, ⊤)) := by
    let e := I.isoRightDerivedObj (C := (Over.mk p).left.Modules) (S p) 0
    apply (ModuleCat.mono_iff_injective e.hom).mp inferInstance
    have hc := natRightDerivedIso_computation (S p) F I 0
    let t := I.toRightDerivedZero' (C := (Over.mk p).left.Modules) (S p)
    have hd : (S p).toRightDerivedZero.app F ≫ e.hom = t ≫ G.homologyπ 0 := by
      erw [I.toRightDerivedZero_eq (C := (Over.mk p).left.Modules) (S p)]
      change t ≫ G.homologyπ 0 ≫ e.inv ≫ e.hom = _
      rw [e.inv_hom_id]
      exact congrArg (fun k : G.cycles 0 ⟶ G.homology 0 => t ≫ k)
        (Category.comp_id (G.homologyπ 0))
    have hl := congr($(hc) v)
    have hr := congr($(hd) (1 : Γ(X, ⊤)))
    have hu := congrArg (fun y => G.homologyπ 0 (t y)) (scalarSection_one p)
    exact hl.trans (hev.trans (hu.trans hr.symm))
  change (S p).rightDerivedZeroIsoSelf.hom.app F
    ((sectionCohomologyIso p 0).inv.app F
      ((sheafCohomologyComparison p 0).hom.app F v)) = _
  rw [show (sheafCohomologyComparison p 0).hom.app F v =
    (sectionCohomologyIso p 0).hom.app F
      ((natRightDerivedIso (S p) 0).hom.app F v)
    from rfl]
  have hcancel (y : ((S p).rightDerived 0).obj F) :
      (sectionCohomologyIso p 0).inv.app F ((sectionCohomologyIso p 0).hom.app F y) = y :=
    congr($(Iso.hom_inv_id_app (sectionCohomologyIso p 0) F) y)
  erw [hcancel, hcomp]
  exact congr($((S p).rightDerivedZeroIsoSelf_inv_hom_id_app F) (1 : Γ(X, ⊤)))

end SchemeFoundations.CechDerivedUnitEvaluation

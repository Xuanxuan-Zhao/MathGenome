import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.FlatPrincipalRestriction
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SeparatedCohomologyLocalization
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.HigherImageBaseChangeMap
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open LinearAlgebraicGroups.Specs.ArithmeticCohomologyBaseChange
open LinearAlgebraicGroups.Specs.OrderedCechComparison
open Specs.SchemeFoundations.SeparatedCohomologyLocalization (basePresheaf localCohomology)
open Specs.SchemeFoundations.DerivedSchemeSections (localCohomologyValue)
open Specs.SchemeFoundations.FlatPrincipalRestriction
open Specs.SchemeFoundations.HigherImageBaseChangeMap
open SchemeFoundations.DerivedSchemeSections (sections sheafify localSheafificationIso localEvaluationIso)
open HomologicalComplex
open scoped AlgebraicGeometry

set_option linter.style.haveILetI false
set_option backward.defeqAttrib.useBackward true

universe u

noncomputable section

namespace SchemeFoundations.FlatPrincipalRestriction

section Localization

open private baseTopIso evalMap evalRestriction evalResolutionIso evalResolutionIso_res
  openPullbackResolution openUnitLift openUnitLift_comm openUnitIsoOnImage
  pushforwardRestrictionIso directImagePresheaf res localizedAdjoint localized_of_square
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SeparatedCohomologyLocalization

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
theorem principalRestrictionComparison : principalRestrictionComparisonType.{u} := by
  intro A X p F a q
  dsimp only
  intro e he
  let Z : SchemeOverRing A := Over.mk p
  let B := Localization.Away a
  let φ := algebraMap A B
  let D : (Spec A).Opens := PrimeSpectrum.basicOpen a
  let Y := (changeBase φ).obj Z
  let j := fibreProjection φ Z
  let hf := fibreProjection_over φ Z
  let η := (Scheme.Modules.pullbackPushforwardAdjunction j).unit
  let R := ModuleCat.restrictScalars.{u} φ
  let g := Spec.map (CommRingCat.ofHom φ)
  letI : IsOpenImmersion g := by dsimp [g, φ, B]; infer_instance
  letI : IsOpenImmersion j :=
    MorphismProperty.pullback_fst _ _ (inferInstanceAs (IsOpenImmersion g))
  have hj : j.opensRange = p ⁻¹ᵁ D := by
    change (pullback.fst p g).opensRange = _
    rw [Scheme.Hom.opensRange_pullbackFst, Scheme.Hom.opensRange_localizationAway]
  let I := injectiveResolution F
  let J := openPullbackResolution j I
  let l := openUnitLift j I
  let K := I.cocomplex
  let T := ((Scheme.Modules.pushforward j).mapHomologicalComplex (.up ℕ)).obj J.cocomplex
  let r := D.leTop
  let m := (ModuleCat.extendRestrictScalarsAdj φ).homEquiv _ _ e.hom
  have hl : m = derivedMapOfLift φ j hf I J l q :=
    (he I J).2 l (openUnitLift_comm j I)
  letI : (sectionsFunctor (k := A) (Over.mk p)).Additive :=
    inferInstanceAs ((sectionsFunctor (k := A) Z).Additive)
  let topIso := Functor.mapHomologicalComplexCompIso (baseTopIso p) (.up ℕ)
  let pushIso :
      ((sectionsFunctor Z).mapHomologicalComplex (.up ℕ)).obj T ≅
        (R.mapHomologicalComplex (.up ℕ)).obj
          (((sectionsFunctor Y).mapHomologicalComplex (.up ℕ)).obj J.cocomplex) :=
    Hom.isoOfComponents (fun n => (pushforwardSectionsIso φ j hf).app (J.cocomplex.X n))
      (fun i k _ => ((pushforwardSectionsIso φ j hf).hom.naturality (J.cocomplex.d i k)).symm)
  let es := I.isoRightDerivedObj (sectionsFunctor Z) q
  let et := (restrictCohomologyIso φ
      (((sectionsFunctor Y).mapHomologicalComplex (.up ℕ)).obj J.cocomplex) q).symm ≪≫
    R.mapIso (J.isoRightDerivedObj (sectionsFunctor Y) q).symm
  let u := homologyMapIso (topIso.app K) q ≪≫ es.symm
  let v := homologyMapIso (topIso.app T ≪≫ pushIso) q ≪≫ et
  have hTop : evalMap p ⊤ l ≫ (topIso.app T ≪≫ pushIso).hom =
      (topIso.app K).hom ≫ sectionsComplexPullback φ j hf l := by
    change evalMap p ⊤ l ≫ (topIso.app T).hom ≫ pushIso.hom =
      (topIso.app K).hom ≫ ((sectionsFunctor Z).mapHomologicalComplex (.up ℕ)).map l ≫
        pushIso.hom
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ pushIso.hom) (topIso.hom.naturality l)).trans (Category.assoc _ _ _))
  have hcompare : homologyMap (evalMap p ⊤ l) q ≫ v.hom = u.hom ≫ m := by
    change homologyMap _ q ≫ homologyMap _ q ≫ et.hom =
      (homologyMap _ q ≫ es.inv) ≫ m
    rw [hl]
    change _ = (homologyMap _ q ≫ es.inv) ≫ es.hom ≫
      homologyMap (sectionsComplexPullback φ j hf l) q ≫ et.hom
    simp only [Category.assoc, es.inv_hom_id_assoc]
    simp only [← Category.assoc, ← homologyMap_comp, hTop]
  have hpre : j ⁻¹ᵁ (p ⁻¹ᵁ D) = j ⁻¹ᵁ (p ⁻¹ᵁ (⊤ : (Spec A).Opens)) := by
    rw [← hj, p.preimage_top, j.preimage_top]
    ext y
    exact ⟨fun _ => trivial, fun _ => ⟨y, rfl⟩⟩
  haveI : IsIso (evalRestriction p r T) := by
    letI (n : ℕ) : IsIso ((evalRestriction p r T).f n) := by
      rw [ConcreteCategory.isIso_iff_bijective]
      exact pushforwardRestrictionIso j ((Opens.map p.base).map r) hpre (J.cocomplex.X n)
    exact Hom.isIso_of_components _
  haveI : IsIso (evalMap p D l) := by
    letI (n : ℕ) : IsIso ((evalMap p D l).f n) := by
      rw [ConcreteCategory.isIso_iff_bijective]
      have := openUnitIsoOnImage j (p ⁻¹ᵁ D) (le_of_eq hj.symm) (K.X n)
      exact ConcreteCategory.bijective_of_isIso ((η.app (K.X n)).val.app (op (p ⁻¹ᵁ D)))
    exact Hom.isIso_of_components _
  let w₁ := asIso (homologyMap (evalMap p D l) q)
  let w₂ := asIso (homologyMap (evalRestriction p r T) q)
  have hres : homologyMap (evalRestriction p r K) q ≫ w₁.hom ≫ w₂.inv =
      homologyMap (evalMap p ⊤ l) q := by
    have hs := (NatTrans.mapHomologicalComplex (res r) (.up ℕ)).naturality
      (((directImagePresheaf p).mapHomologicalComplex (.up ℕ)).map l)
    change evalMap p ⊤ l ≫ evalRestriction p r T =
      evalRestriction p r K ≫ evalMap p D l at hs
    change homologyMap (evalRestriction p r K) q ≫
      homologyMap (evalMap p D l) q ≫ inv (homologyMap (evalRestriction p r T) q) = _
    rw [← Category.assoc, ← homologyMap_comp, ← hs, homologyMap_comp,
      Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  refine ⟨evalResolutionIso p I ⊤ q ≪≫ u, evalResolutionIso p I D q ≪≫ w₁ ≪≫ w₂.symm ≪≫ v, ?_⟩
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [← Category.assoc, evalResolutionIso_res, Category.assoc,
    ← Category.assoc w₁.hom, ← Category.assoc (homologyMap (evalRestriction p r K) q),
    hres, hcompare]

set_option backward.isDefEq.respectTransparency false in
theorem principalRestrictionLocalizes : principalRestrictionLocalizesType.{u} := by
  intro A X p _ _ F _ a h q
  obtain ⟨e, he⟩ := h q
  obtain ⟨u, v, huv⟩ := principalRestrictionComparison p F a q e he
  exact localized_of_square a _ _ u.hom v.hom huv (localizedAdjoint a _ _ e)

end Localization

section Sheafification

open private baseEval sectionRestriction topScalar baseMap tildeToSheafification
  isIso_tildeToSheafification tildeToSheafification_app principalEquiv
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SeparatedCohomologyLocalization

set_option backward.isDefEq.respectTransparency false in
theorem sheafificationOfPrincipalLocalization :
    sheafificationOfPrincipalLocalizationType.{u} := by
  intro A P hP
  let t := tildeToSheafification P
  letI : IsIso t := isIso_tildeToSheafification P hP
  refine ⟨(SheafOfModules.isQuasicoherent (Spec A).ringCatSheaf).prop_of_iso
    (asIso t) inferInstance, ?_⟩
  intro a
  let D : (Spec A).Opens := PrimeSpectrum.basicOpen a
  let G := Scheme.Modules.toPresheafOfModules (Spec A)
  let E := baseEval D
  let R := ModuleCat.restrictScalars (sectionRestriction D) ⋙ topScalar A
  let v := (baseMap (sheafificationUnit P)).app (op D)
  have h : (G ⋙ E).map t = (principalEquiv P hP a).hom ≫ v :=
    tildeToSheafification_app P hP a
  haveI : IsIso ((principalEquiv P hP a).hom ≫ v) := h ▸ (G ⋙ E).map_isIso t
  haveI : IsIso v := IsIso.of_isIso_comp_left (principalEquiv P hP a).hom v
  have hv : IsIso (R.map ((sheafificationUnit P).app (op D))) := by
    change IsIso v
    infer_instance
  exact @isIso_of_reflects_iso _ _ _ _ _ _ ((sheafificationUnit P).app (op D)) R hv inferInstance

set_option backward.isDefEq.respectTransparency false in
theorem higherImageQuasicoherentOfPrincipalLocalization :
    higherImageQuasicoherentOfPrincipalLocalizationType.{u} := by
  intro A X p F q hP
  exact (SheafOfModules.isQuasicoherent (Spec A).ringCatSheaf).prop_of_iso
    ((localSheafificationIso p q).app F) (sheafificationOfPrincipalLocalization _ hP).1

end Sheafification

section SectionClasses

open private openHomologyMate from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.HigherImageBaseChangeMap
open private compareHomology_comp from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RightDerivedHomologyEdgeCoherence
open AdvancedHomologicalAlgebra.HigherDirectImageLocalDescription
  (associateAdditive forgetAssociateIso sheafifyHomologyIso)

set_option backward.isDefEq.respectTransparency false in
private lemma compareHomologyExact {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] (L : C ⥤ D) [L.Additive] [PreservesFiniteLimits L]
    [PreservesFiniteColimits L] (T : ShortComplex C) :
    compareHomology L T = (T.mapHomologyIso L).hom := by
  let c := ShortComplex.LeftHomologyData.canonical T
  let d := c.map L
  have hc : compareCycles L T = d.cyclesIso.hom := by
    apply (cancel_mono (L.map T.iCycles)).mp
    rw [compareCycles_i]
    exact d.cyclesIso_hom_comp_i.symm
  have hd : compareHomology L T = d.homologyIso.hom := by
    apply (cancel_epi (T.map L).homologyπ).mp
    rw [compareHomology_π, hc, ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom]
    rfl
  have hi : c.cyclesIso.hom = 𝟙 T.cycles := by
    apply (cancel_mono T.iCycles).mp
    exact c.cyclesIso_hom_comp_i.trans (Category.id_comp _).symm
  have hj : c.homologyIso.hom = 𝟙 c.H := by
    apply (cancel_epi T.homologyπ).mp
    exact (c.homologyπ_comp_homologyIso_hom).trans
      ((congrArg (· ≫ T.homologyπ) hi).trans
        ((Category.id_comp _).trans (Category.comp_id _).symm))
  have hk : c.homologyIso.inv = 𝟙 c.H := by
    apply (cancel_mono c.homologyIso.hom).mp
    exact c.homologyIso.inv_hom_id.trans
      (hj.symm.trans (Category.id_comp c.homologyIso.hom).symm)
  rw [hd, c.mapHomologyIso_eq L]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, hk,
    CategoryTheory.Functor.map_id]
  exact (Category.comp_id d.homologyIso.hom).symm

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
private lemma classMapOnComplex {S : Scheme.{u}} (K : CochainComplex.Plus S.Modules)
    (U : S.Opens) (q : ℕ) :
    let G := Scheme.Modules.toPresheafOfModules S
    let E := PresheafOfModules.evaluation.{u} S.ringCatSheaf.obj (op U)
    let Q := (G.mapHomologicalComplex (.up ℤ)).obj K.obj
    ((Q.sc (q : ℤ)).mapHomologyIso E).inv ≫ sectionClassMap U K.obj q =
      (sheafificationUnit (Q.homology (q : ℤ))).app (op U) ≫
        (sections U).map (sheafifyHomologyIso S.ringCatSheaf K.obj (q : ℤ)).hom := by
  let L := sheafify S
  let G := Scheme.Modules.toPresheafOfModules S
  let E := PresheafOfModules.evaluation.{u} S.ringCatSheaf.obj (op U)
  let adj : L ⊣ G := PresheafOfModules.sheafificationAdjunction (𝟙 S.ringCatSheaf.obj)
  let n : ℤ := q
  let Q := (G.mapHomologicalComplex (.up ℤ)).obj K.obj
  let κ := sheafifyHomologyIso S.ringCatSheaf K.obj n
  letI : L.Additive := inferInstanceAs
    ((AdvancedHomologicalAlgebra.HigherDirectImageLocalTheory.associate S.ringCatSheaf).Additive)
  letI : PreservesFiniteColimits L := inferInstanceAs
    (PreservesFiniteColimits (PresheafOfModules.sheafification.{u} (𝟙 S.ringCatSheaf.obj)))
  letI : PreservesFiniteLimits L := inferInstanceAs
    (PreservesFiniteLimits (PresheafOfModules.sheafification.{u} (𝟙 S.ringCatSheaf.obj)))
  letI : PreservesFiniteLimits G := inferInstanceAs
    (PreservesFiniteLimits (SheafOfModules.forget.{u} S.ringCatSheaf))
  let ε := (adj.counit.mapHomologicalComplex (.up ℤ)).app K.obj
  let H := adj.homEquiv (Q.homology n) (K.obj.homology n)
  have h₁ : homologyMap (𝟙 Q) n ≫ (termwiseHomology G n).app K.obj =
      compareHomology G (K.obj.sc n) := by
    rw [homologyMap_id]
    exact Category.id_comp _
  have h₂ : (L.mapHomologicalComplex (.up ℤ)).map (𝟙 Q) ≫ ε = ε := by
    exact (congrArg (· ≫ ε) ((L.mapHomologicalComplex (.up ℤ)).map_id Q)).trans
      (Category.id_comp _)
  have hmate : compareHomology L (Q.sc n) ≫
      H.symm (compareHomology G (K.obj.sc n)) = homologyMap ε n :=
    (congrArg (fun t => compareHomology L (Q.sc n) ≫ H.symm t) h₁).symm.trans
      ((openHomologyMate adj (J := K) (𝟙 Q) n).trans (congrArg (homologyMap · n) h₂))
  let β := (Functor.mapHomologicalComplexCompIso (forgetAssociateIso S.ringCatSheaf)
    (.up ℤ)).app K.obj ≪≫ (Functor.mapHomologicalComplexIdIso S.Modules (.up ℤ)).app K.obj
  have hε : β.hom = ε := by
    apply HomologicalComplex.Hom.ext
    funext i
    change (adj.counit.app (K.obj.X i)) ≫ 𝟙 _ = adj.counit.app (K.obj.X i)
    exact Category.comp_id _
  have hk : κ.hom = H.symm (compareHomology G (K.obj.sc n)) := by
    change ((Q.sc n).mapHomologyIso L).inv ≫ homologyMap β.hom n = _
    rw [hε, ← hmate, compareHomologyExact, Iso.inv_hom_id_assoc]
  have hunit : adj.unit.app (Q.homology n) ≫ G.map κ.hom =
      compareHomology G (K.obj.sc n) :=
    (adj.homEquiv_unit (Q.homology n) (K.obj.homology n) κ.hom).symm.trans ((congrArg H hk).trans (H.apply_symm_apply _))
  change ((Q.sc n).mapHomologyIso E).inv ≫ compareHomology (G ⋙ E) (K.obj.sc n) =
    E.map (adj.unit.app (Q.homology n)) ≫ E.map (G.map κ.hom)
  have hcomp : compareHomology (G ⋙ E) (K.obj.sc n) =
      ((Q.sc n).mapHomologyIso E).hom ≫ E.map (compareHomology G (K.obj.sc n)) :=
    (compareHomology_comp G E (K.obj.sc n)).trans
      (congrArg (· ≫ E.map (compareHomology G (K.obj.sc n)))
        (compareHomologyExact E (Q.sc n)))
  rw [hcomp, Iso.inv_hom_id_assoc, ← E.map_comp, hunit]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
theorem sectionClassNormalization : sectionClassNormalizationType.{u} := by
  intro X S p U F I q
  let K := (Scheme.Modules.pushforward p).mapCochainComplexPlus.obj I.complex
  let G := Scheme.Modules.toPresheafOfModules S
  let E := PresheafOfModules.evaluation.{u} S.ringCatSheaf.obj (op U)
  let L := sheafify S
  let adj : L ⊣ G := PresheafOfModules.sheafificationAdjunction (𝟙 S.ringCatSheaf.obj)
  let Q := (G.mapHomologicalComplex (.up ℤ)).obj K.obj
  let c := modelIso (Scheme.Modules.pushforward p ⋙ G) I q
  let κ := sheafifyHomologyIso S.ringCatSheaf K.obj (q : ℤ)
  change (E.map c.hom ≫ ((Q.sc (q : ℤ)).mapHomologyIso E).inv) ≫ sectionClassMap U K.obj q =
    E.map (adj.unit.app _) ≫ E.map (G.map (L.map c.hom ≫ κ.hom))
  rw [Category.assoc, classMapOnComplex K U q]
  change E.map c.hom ≫ E.map (adj.unit.app _) ≫ E.map (G.map κ.hom) = _
  have hnat : c.hom ≫ adj.unit.app (Q.homology (q : ℤ)) =
      adj.unit.app _ ≫ G.map (L.map c.hom) := adj.unit.naturality c.hom
  simp only [Functor.map_comp]
  rw [← Category.assoc, ← E.map_comp]
  exact (congrArg (fun m => E.map m ≫ E.map (G.map κ.hom)) hnat).trans (by
    rw [E.map_comp, Category.assoc])

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- On an injective model the class map, transported to the inverse-image
cohomology and higher direct image, is the sheafification unit on sections. -/
theorem sectionClassNormalizationOnDerivedValues {X S : Scheme.{u}}
    (p : X ⟶ S) (U : S.Opens) (F : X.Modules) (I : Model F) (q : ℕ) :
    let K := ((Scheme.Modules.pushforward p).mapHomologicalComplex (.up ℤ)).obj I.complex.obj
    let src := (localEvaluationIso p U q).app F
    let tgt := (localSheafificationIso p q).app F
    src.inv ≫ (classSourceIso p U I q).hom ≫ sectionClassMap U K q ≫
        (sections U).map ((classTargetIso p I q).inv ≫ tgt.hom) =
      src.inv ≫ (sheafificationUnit ((localCohomologyValue p q).obj F)).app (op U) ≫
        (sections U).map tgt.hom := by
  dsimp only
  let E := sections U
  let src := (localEvaluationIso p U q).app F
  let tgt := (localSheafificationIso p q).app F
  let c := classTargetIso p I q
  let K := ((Scheme.Modules.pushforward p).mapHomologicalComplex (.up ℤ)).obj I.complex.obj
  let η := (sheafificationUnit ((localCohomologyValue p q).obj F)).app (op U)
  have h : (classSourceIso p U I q).hom ≫ sectionClassMap U K q = η ≫ E.map c.hom :=
    sectionClassNormalization p U F I q
  have he : E.map c.hom ≫ E.map (c.inv ≫ tgt.hom) = E.map tgt.hom :=
    (E.map_comp _ _).symm.trans (congrArg E.map (c.hom_inv_id_assoc _))
  have hw := congrArg (fun k => src.inv ≫ k ≫ E.map (c.inv ≫ tgt.hom)) h
  simpa only [Category.assoc, he] using hw

set_option backward.isDefEq.respectTransparency false in
theorem sectionClassIsoOfPrincipalLocalization :
    sectionClassIsoOfPrincipalLocalizationType.{u} := by
  intro A X p F q hP I
  let P := localCohomology p F q
  haveI hη : IsIso ((sheafificationUnit P).app (op (⊤ : (Spec A).Opens))) := by
    have h := (sheafificationOfPrincipalLocalization P hP).2 (1 : A)
    rwa [PrimeSpectrum.basicOpen_one] at h
  let K := ((Scheme.Modules.pushforward p).mapHomologicalComplex (.up ℤ)).obj I.complex.obj
  have h := sectionClassNormalization p ⊤ F I q
  haveI : IsIso ((sections (⊤ : (Spec A).Opens)).map (classTargetIso p I q).hom) :=
    (sections (⊤ : (Spec A).Opens)).map_isIso _
  haveI : IsIso ((classSourceIso p ⊤ I q).hom ≫ sectionClassMap ⊤ K q) :=
    h.symm ▸ (inferInstance : IsIso ((sheafificationUnit P).app (op ⊤) ≫
      (sections (⊤ : (Spec A).Opens)).map (classTargetIso p I q).hom))
  exact IsIso.of_isIso_comp_left (classSourceIso p ⊤ I q).hom (sectionClassMap ⊤ K q)

theorem higherImageAndSectionClassOfAwayBaseChange :
    higherImageAndSectionClassOfAwayBaseChangeType.{u} := by
  intro A X p _ _ F hF h q
  have hP : PrincipalRestrictions (localCohomology p F q) :=
    fun s => principalRestrictionLocalizes p F hF s (h s) q
  exact ⟨higherImageQuasicoherentOfPrincipalLocalization p F q hP,
    sectionClassIsoOfPrincipalLocalization p F q hP⟩

end SectionClasses

end SchemeFoundations.FlatPrincipalRestriction

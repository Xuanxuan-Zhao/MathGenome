import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SeparatedCohomologyLocalization
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineCoverCohomology
import MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Cohomology.ArithmeticCohomologyBaseChange
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Flat.Localization
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Localization

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite TopologicalSpace
open LinearAlgebraicGroups.Specs.OrderedCechComparison
open LinearAlgebraicGroups.Specs.ArithmeticCohomologyBaseChange
open Specs.SchemeFoundations.SeparatedCohomologyLocalization
open SchemeFoundations.DerivedSchemeSections (localEvaluationIso localSheafificationIso sections baseScalars)
open Specs.SchemeFoundations.DerivedSchemeSections (rightDerivedPostcompose rightDerivedIso)
open HomologicalComplex
open scoped AlgebraicGeometry

set_option linter.style.haveILetI false

universe u
noncomputable section

namespace SchemeFoundations.SeparatedCohomologyLocalization

theorem flatBaseChange : flatBaseChangeType.{u} := by
  intro A B _ _ φ hφ X _ hX F hF
  have : IsSeparated (terminal.from X.left) := by
    rw [← terminal.comp_from X.hom]
    infer_instance
  exact LinearAlgebraicGroups.Cohomology.ArithmeticCohomologyBaseChange.flatBaseChange
    φ hφ X F hF

private abbrev directImagePresheaf {X Y : Scheme.{u}} (p : X ⟶ Y) :=
  Scheme.Modules.pushforward p ⋙ Scheme.Modules.toPresheafOfModules Y

private abbrev sectionRestriction {A : CommRingCat.{u}} (U : (Spec A).Opens) :=
  ((Spec A).ringCatSheaf.obj.map
    ((initialOpOfTerminal isTerminalTop).to (op U))).hom

private abbrev topScalar (A : CommRingCat.{u}) :=
  ModuleCat.restrictScalars (Scheme.ΓSpecIso A).inv.hom

private abbrev baseEval {A : CommRingCat.{u}} (U : (Spec A).Opens) :
    (Spec A).PresheafOfModules ⥤ ModuleCat.{u} A :=
  PresheafOfModules.evaluation _ (op U) ⋙
    ModuleCat.restrictScalars (sectionRestriction U) ⋙ topScalar A

private instance {A : CommRingCat.{u}} (U : (Spec A).Opens) : (baseEval U).Additive where
  map_add := by intros; rfl

private instance {A : CommRingCat.{u}} (U : (Spec A).Opens) :
    (baseEval U).PreservesHomology := by
  let E := PresheafOfModules.evaluation.{u} (Spec A).ringCatSheaf.obj (op U)
  let R := ModuleCat.restrictScalars.{u} (sectionRestriction U)
  let T := topScalar A
  let hELimits : PreservesFiniteLimits E := inferInstanceAs
    (PreservesFiniteLimits (PresheafOfModules.evaluation.{u} (Spec A).ringCatSheaf.obj (op U)))
  let hEColimits : PreservesFiniteColimits E := inferInstanceAs
    (PreservesFiniteColimits (PresheafOfModules.evaluation.{u} (Spec A).ringCatSheaf.obj (op U)))
  let hRLimits : PreservesFiniteLimits R := inferInstanceAs (PreservesFiniteLimits
    (ModuleCat.restrictScalars.{u} (sectionRestriction U)))
  let hRColimits : PreservesFiniteColimits R := inferInstanceAs (PreservesFiniteColimits
    (ModuleCat.restrictScalars.{u} (sectionRestriction U)))
  let hTLimits : PreservesFiniteLimits T := inferInstanceAs (PreservesFiniteLimits
    (ModuleCat.restrictScalars.{u} (Scheme.ΓSpecIso A).inv.hom))
  let hTColimits : PreservesFiniteColimits T := inferInstanceAs (PreservesFiniteColimits
    (ModuleCat.restrictScalars.{u} (Scheme.ΓSpecIso A).inv.hom))
  let hRTLimits := @comp_preservesFiniteLimits _ _ _ _ _ _ R T hRLimits hTLimits
  let hRTColimits := @comp_preservesFiniteColimits _ _ _ _ _ _ R T hRColimits hTColimits
  letI : PreservesFiniteLimits (E ⋙ R ⋙ T) :=
    @comp_preservesFiniteLimits _ _ _ _ _ _ E (R ⋙ T) hELimits hRTLimits
  letI : PreservesFiniteColimits (E ⋙ R ⋙ T) :=
    @comp_preservesFiniteColimits _ _ _ _ _ _ E (R ⋙ T) hEColimits hRTColimits
  exact Functor.preservesHomologyOfExact (E ⋙ R ⋙ T)

private def res {A : CommRingCat.{u}} {U V : (Spec A).Opens} (i : V ⟶ U) :
    baseEval U ⟶ baseEval V where
  app P := (basePresheaf P).map i.op
  naturality P Q g := by
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun x => (PresheafOfModules.naturality_apply g i.op x).symm

set_option backward.isDefEq.respectTransparency false in
private def preimageTopEvalIso {A : CommRingCat.{u}} {X : Scheme.{u}} (p : X ⟶ Spec A) :
    directImagePresheaf p ⋙ baseEval ⊤ ≅ sections (⊤ : X.Opens) ⋙ baseScalars p ⊤ := by
  have h : sectionRestriction (⊤ : (Spec A).Opens) = RingHom.id _ := by
    change ((Spec A).ringCatSheaf.obj.map _).hom = _
    rw [show (initialOpOfTerminal isTerminalTop).to (op (⊤ : (Spec A).Opens)) =
      𝟙 _ from Subsingleton.elim _ _]
    exact congrArg RingCat.Hom.hom ((Spec A).ringCatSheaf.obj.map_id (op ⊤))
  let U := p ⁻¹ᵁ (⊤ : (Spec A).Opens)
  let e₀ : directImagePresheaf p ⋙ PresheafOfModules.evaluation _ (op ⊤) ≅
      sections U ⋙ ModuleCat.restrictScalars (p.app ⊤).hom := Iso.refl _
  let e₁ : baseEval (⊤ : (Spec A).Opens) ≅
      PresheafOfModules.evaluation _ (op ⊤) ⋙ topScalar A :=
    isoWhiskerLeft _ (isoWhiskerRight (ModuleCat.restrictScalarsId' _ h) _ ≪≫
      (topScalar A).leftUnitor)
  let e₂ : ModuleCat.restrictScalars (p.app ⊤).hom ⋙ topScalar A ≅ baseScalars p U :=
    by
      unfold topScalar baseScalars
      refine (ModuleCat.restrictScalarsComp' (Scheme.ΓSpecIso A).inv.hom
        (p.app ⊤).hom _ ?_).symm
      rw [p.app_eq_appLE]
      rfl
  exact isoWhiskerLeft _ e₁ ≪≫ (Functor.associator _ _ _).symm ≪≫
    isoWhiskerRight e₀ _ ≪≫ Functor.associator _ _ _ ≪≫ isoWhiskerLeft _ e₂ ≪≫
    eqToIso (congrArg (fun V => sections V ⋙ baseScalars p V) p.preimage_top)

set_option backward.isDefEq.respectTransparency false in
private def globalEvaluationIso {A : CommRingCat.{u}} {X : Scheme.{u}}
    (p : X ⟶ Spec A) (F : X.Modules) (q : ℕ) :
    (basePresheaf (localCohomology p F q)).obj (op ⊤) ≅
      (Specs.SchemeFoundations.DerivedSchemeSections.baseCohomologyValue p ⊤ q).obj F :=
  ((rightDerivedPostcompose (directImagePresheaf p) (baseEval ⊤) q).symm ≪≫
    rightDerivedIso (preimageTopEvalIso p) q ≪≫
    rightDerivedPostcompose (sections (⊤ : X.Opens)) (baseScalars p ⊤) q).app F

theorem globalEvaluation : globalEvaluationType.{u} :=
  fun p F q => ⟨globalEvaluationIso p F q⟩

private abbrev directImageComplex {X Y : Scheme.{u}} (p : X ⟶ Y)
    {F : X.Modules} (I : InjectiveResolution F) :=
  ((directImagePresheaf p).mapHomologicalComplex (.up ℕ)).obj I.cocomplex

private def evalResolutionIso {A : CommRingCat.{u}} {X : Scheme.{u}}
    (p : X ⟶ Spec A) {F : X.Modules} (I : InjectiveResolution F)
    (U : (Spec A).Opens) (q : ℕ) :
    (basePresheaf (localCohomology p F q)).obj (op U) ≅
      ((baseEval U).mapHomologicalComplex (.up ℕ) |>.obj
        (directImageComplex p I)).homology q :=
  (baseEval U).mapIso (I.isoRightDerivedObj (directImagePresheaf p) q) ≪≫
    (((directImageComplex p I).sc q).mapHomologyIso (baseEval U)).symm

set_option backward.isDefEq.respectTransparency false in
private theorem evalResolutionIso_res {A : CommRingCat.{u}} {X : Scheme.{u}}
    (p : X ⟶ Spec A) {F : X.Modules} (I : InjectiveResolution F)
    {U V : (Spec A).Opens} (i : V ⟶ U) (q : ℕ) :
    (basePresheaf (localCohomology p F q)).map i.op ≫ (evalResolutionIso p I V q).hom =
      (evalResolutionIso p I U q).hom ≫
        homologyMap ((NatTrans.mapHomologicalComplex (res i) (.up ℕ)).app
          (directImageComplex p I)) q := by
  let K := directImageComplex p I
  let α := (I.isoRightDerivedObj (directImagePresheaf p) q).hom
  change (res i).app _ ≫ (baseEval V).map α ≫ ((K.sc q).mapHomologyIso (baseEval V)).inv =
    ((baseEval U).map α ≫ ((K.sc q).mapHomologyIso (baseEval U)).inv) ≫
      ShortComplex.homologyMap ((K.sc q).mapNatTrans (res i))
  rw [← (res i).naturality_assoc α, Category.assoc]
  change (baseEval U).map α ≫ (res i).app (K.sc q).homology ≫ _ = _
  rw [NatTrans.app_homology (res i) (K.sc q), Category.assoc, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

private def baseTopIso {A : CommRingCat.{u}} {X : Scheme.{u}} (p : X ⟶ Spec A) :
    directImagePresheaf p ⋙ baseEval ⊤ ≅ sectionsFunctor (Over.mk p) :=
  preimageTopEvalIso p ≪≫
    (eqToIso (Specs.SchemeFoundations.AffineCoverCohomology.sectionsFunctor_eq p)).symm

private theorem openPullbackInjective {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]
    (M : X.Modules) (hM : Injective M) :
    Injective ((Scheme.Modules.pullback j).obj M) := by
  let U := j.opensRange
  let e := IsOpenImmersion.isoOfRangeEq j U.ι (congrArg SetLike.coe U.opensRange_ι).symm
  have he : e.hom ≫ U.ι = j := IsOpenImmersion.isoOfRangeEq_hom_fac .. 
  let E : U.toScheme.Modules ≌ Y.Modules :=
    CategoryTheory.Equivalence.mk (Scheme.Modules.pullback e.hom) (Scheme.Modules.pullback e.inv)
      ((Scheme.Modules.pullbackId _).symm ≪≫ (Scheme.Modules.pullbackCongr e.inv_hom_id).symm ≪≫
        (Scheme.Modules.pullbackComp e.inv e.hom).symm)
      (Scheme.Modules.pullbackComp e.hom e.inv ≪≫
        Scheme.Modules.pullbackCongr e.hom_inv_id ≪≫ Scheme.Modules.pullbackId _)
  have : (Scheme.Modules.pullback e.hom).IsEquivalence := E.isEquivalence_functor
  let eM := ((Scheme.Modules.pullback e.hom).mapIso
      ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app M)) ≪≫
    ((Scheme.Modules.pullbackComp e.hom U.ι).app M) ≪≫
    ((Scheme.Modules.pullbackCongr he).app M)
  exact Injective.of_iso eM (Functor.injective_obj_of_injective _ 
    (SchemeFoundations.DerivedSchemeSections.openRestrictionInjective U M hM))

set_option backward.isDefEq.respectTransparency false in
private def openPullbackResolution {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]
    {M : X.Modules} (I : InjectiveResolution M) :
    InjectiveResolution ((Scheme.Modules.pullback j).obj M) := by
  let L := Scheme.Modules.pullback j
  letI : L.PreservesHomology := LinearAlgebraicGroups.FlatCohomology.flatPullbackExact j
  let C := L.mapHomologicalComplex (.up ℕ)
  refine ⟨C.obj I.cocomplex, fun n => openPullbackInjective j _ (I.injective n),
    (singleMapHomologicalComplex L (.up ℕ) 0).inv.app M ≫ C.map I.ι, ?_⟩
  have := quasiIso_map_of_preservesHomology I.ι L
  infer_instance

private abbrev evalComplex {A : CommRingCat.{u}} {X : Scheme.{u}} (p : X ⟶ Spec A)
    (U : (Spec A).Opens) (K : CochainComplex X.Modules ℕ) :=
  ((baseEval U).mapHomologicalComplex (.up ℕ)).obj
    (((directImagePresheaf p).mapHomologicalComplex (.up ℕ)).obj K)

private abbrev evalRestriction {A : CommRingCat.{u}} {X : Scheme.{u}} (p : X ⟶ Spec A)
    {U V : (Spec A).Opens} (i : V ⟶ U) (K : CochainComplex X.Modules ℕ) :
    evalComplex p U K ⟶ evalComplex p V K :=
  (NatTrans.mapHomologicalComplex (res i) (.up ℕ)).app
    (((directImagePresheaf p).mapHomologicalComplex (.up ℕ)).obj K)

private def evalMap {A : CommRingCat.{u}} {X : Scheme.{u}} (p : X ⟶ Spec A)
    (U : (Spec A).Opens) {K L : CochainComplex X.Modules ℕ} (f : K ⟶ L) :
    evalComplex p U K ⟶ evalComplex p U L :=
  ((baseEval U).mapHomologicalComplex (.up ℕ)).map
    (((directImagePresheaf p).mapHomologicalComplex (.up ℕ)).map f)

set_option backward.isDefEq.respectTransparency false in
private theorem openUnitIsoOnImage {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]
    (W : X.Opens) (hW : W ≤ j.opensRange) (M : X.Modules) :
    IsIso (((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app M).val.app (op W)) := by
  let E := Scheme.Modules.restrictFunctorIsoPullback j
  rw [← Adjunction.unit_leftAdjointUniq_hom_app (Scheme.Modules.restrictAdjunction j)
    (Scheme.Modules.pullbackPushforwardAdjunction j) M]
  change IsIso (((Scheme.Modules.restrictAdjunction j).unit.app M).val.app (op W) ≫
    ((Scheme.Modules.pushforward j).map (E.hom.app M)).val.app (op W))
  have : IsIso (((Scheme.Modules.restrictAdjunction j).unit.app M).val.app (op W)) := by
    have hw : j ''ᵁ j ⁻¹ᵁ W = W := by
      rw [j.image_preimage_eq_opensRange_inf, inf_eq_right.mpr hW]
    rw [ConcreteCategory.isIso_iff_bijective]
    change Function.Bijective (((Scheme.Modules.restrictAdjunction j).unit.app M).app W)
    rw [Scheme.Modules.restrictAdjunction_unit_app_app]
    have hh : homOfLE (j.image_preimage_le W) = eqToHom hw := Subsingleton.elim _ _
    rw [hh]
    exact ConcreteCategory.bijective_of_isIso _
  have : IsIso (((Scheme.Modules.pushforward j).map (E.hom.app M)).val.app (op W)) :=
    Functor.map_isIso
      (Scheme.Modules.toPresheafOfModules X ⋙ PresheafOfModules.evaluation _ (op W))
      ((Scheme.Modules.pushforward j).map (E.hom.app M))
  infer_instance

set_option backward.isDefEq.respectTransparency false in
private theorem pushforwardRestrictionIso {X Y : Scheme.{u}} (j : Y ⟶ X)
    {U V : X.Opens} (i : V ⟶ U) (h : j ⁻¹ᵁ V = j ⁻¹ᵁ U) (M : Y.Modules) :
    Function.Bijective (((Scheme.Modules.pushforward j).obj M).val.map i.op) := by
  change Function.Bijective (M.presheaf.map ((Opens.map j.base).map i).op)
  have hi : (Opens.map j.base).map i = eqToHom h := Subsingleton.elim _ _
  rw [hi]
  exact ConcreteCategory.bijective_of_isIso _

private abbrev openUnitLift {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]
    {M : X.Modules} (I : InjectiveResolution M) :
    I.cocomplex ⟶ ((Scheme.Modules.pushforward j).mapHomologicalComplex (.up ℕ)).obj
      (openPullbackResolution j I).cocomplex :=
  (NatTrans.mapHomologicalComplex (Scheme.Modules.pullbackPushforwardAdjunction j).unit
    (.up ℕ)).app I.cocomplex

set_option backward.isDefEq.respectTransparency false in
private theorem openUnitLift_comm {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]
    {M : X.Modules} (I : InjectiveResolution M) :
    I.ι.f 0 ≫ (openUnitLift j I).f 0 =
      (Scheme.Modules.pullbackPushforwardAdjunction j).unit.app M ≫
        (Scheme.Modules.pushforward j).map ((openPullbackResolution j I).ι.f 0) := by
  change I.ι.f 0 ≫ (Scheme.Modules.pullbackPushforwardAdjunction j).unit.app _ =
    (Scheme.Modules.pullbackPushforwardAdjunction j).unit.app M ≫
      (Scheme.Modules.pushforward j).map
        (((singleMapHomologicalComplex (Scheme.Modules.pullback j) (.up ℕ) 0).inv.app M).f 0 ≫
          (Scheme.Modules.pullback j).map (I.ι.f 0))
  have h : ((singleMapHomologicalComplex (Scheme.Modules.pullback j) (.up ℕ) 0).inv.app M).f 0 =
      𝟙 ((Scheme.Modules.pullback j).obj M) := by
    rw [singleMapHomologicalComplex_inv_app_self]
    simp only [CochainComplex.single₀ObjXSelf, Iso.refl_hom, Iso.refl_inv]
    change 𝟙 _ ≫ (Scheme.Modules.pullback j).map (𝟙 M) = 𝟙 _
    simp
  rw [h]
  let L := Scheme.Modules.pullback j
  let P := Scheme.Modules.pushforward j
  let η := (Scheme.Modules.pullbackPushforwardAdjunction j).unit
  have hh : I.ι.f 0 ≫ η.app (I.cocomplex.X 0) = η.app M ≫ P.map (L.map (I.ι.f 0)) :=
    η.naturality (I.ι.f 0)
  exact hh.trans (congrArg (η.app M ≫ ·)
    (congrArg (fun f : L.obj M ⟶ L.obj (I.cocomplex.X 0) => P.map f)
      (Category.id_comp (L.map (I.ι.f 0))).symm))

set_option backward.isDefEq.respectTransparency false in
private theorem localizedAdjoint {A : Type u} [CommRing A] (a : A)
    (M : ModuleCat.{u} A) (N : ModuleCat.{u} (Localization.Away a))
    (e : (ModuleCat.extendScalars (algebraMap A (Localization.Away a))).obj M ≅ N) :
    IsLocalizedModule.Away a
      ((ModuleCat.extendRestrictScalarsAdj (algebraMap A (Localization.Away a))).homEquiv _ _
        e.hom).hom := by
  let B := Localization.Away a
  let φ := algebraMap A B
  let R := ModuleCat.restrictScalars φ
  let adj := ModuleCat.extendRestrictScalarsAdj φ
  let N' := R.obj N
  letI : Module B N' := N.isModule
  letI : IsScalarTower A B N' := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let f : M ⟶ N' := adj.homEquiv _ _ e.hom
  apply (isLocalizedModule_iff_isBaseChange (Submonoid.powers a) B f.hom).2
  apply IsBaseChange.of_lift_unique
  intro Q _ _ _ _ g
  letI : AddCommGroup Q := Module.addCommMonoidToAddCommGroup B
  let Q' := ModuleCat.of B Q
  let k : M ⟶ R.obj Q' := ModuleCat.ofHom (X := M) (Y := R.obj Q')
    { toFun := g, map_add' := map_add g,
      map_smul' := fun r x => (g.map_smul r x).trans (IsScalarTower.algebraMap_smul B r (g x)).symm }
  let l := e.inv ≫ (adj.homEquiv _ _).symm k
  have hl : f ≫ R.map l = k := by
    rw [← adj.homEquiv_naturality_right]
    change adj.homEquiv _ _ (e.hom ≫ e.inv ≫ _) = k
    rw [Iso.hom_inv_id_assoc, Equiv.apply_symm_apply]
  refine ⟨l.hom, LinearMap.ext fun x => ConcreteCategory.congr_hom hl x, ?_⟩
  intro g' hg'
  have h : f ≫ R.map (ModuleCat.ofHom (X := N) (Y := Q') g') = k :=
    ModuleCat.hom_ext (LinearMap.ext fun x => LinearMap.congr_fun hg' x)
  have hh : l = ModuleCat.ofHom (X := N) (Y := Q') g' := by
    apply (cancel_epi e.hom).mp
    apply (adj.homEquiv _ _).injective
    rw [adj.homEquiv_naturality_right, adj.homEquiv_naturality_right, hl, h]
  exact congrArg ModuleCat.Hom.hom hh.symm

private theorem localized_of_square {A : Type u} [CommRing A] (a : A)
    {M N M' N' : ModuleCat.{u} A} (r : M ⟶ N) (s : M' ⟶ N')
    (u : M ⟶ M') (v : N ⟶ N') [IsIso u] [IsIso v]
    (h : r ≫ v = u ≫ s) (hs : IsLocalizedModule.Away a s.hom) :
    IsLocalizedModule.Away a r.hom := by
  apply (IsLocalizedModule.comp_iff_of_bijective_left (Submonoid.powers a) v.hom
    (ConcreteCategory.bijective_of_isIso v)).1
  rw [← ModuleCat.hom_comp, h, ModuleCat.hom_comp]
  exact (IsLocalizedModule.comp_iff_of_bijective_right (Submonoid.powers a) u.hom
    (ConcreteCategory.bijective_of_isIso u)).2 hs

set_option backward.isDefEq.respectTransparency false in
private theorem restrictionLocalizes {A : CommRingCat.{u}} (X : SchemeOverRing A)
    [CompactSpace X.left] [IsSeparated X.hom] (F : X.left.Modules) (hF : F.IsQuasicoherent)
    (a : A) (q : ℕ) :
    IsLocalizedModule.Away a
      ((basePresheaf (localCohomology X.hom F q)).map (PrimeSpectrum.basicOpen a).leTop.op).hom := by
  let B := Localization.Away a
  let φ := algebraMap A B
  let D : (Spec A).Opens := PrimeSpectrum.basicOpen a
  let p := X.hom
  let Y := (changeBase φ).obj X
  let j := fibreProjection φ X
  let hf := fibreProjection_over φ X
  let η := (Scheme.Modules.pullbackPushforwardAdjunction j).unit
  let R := ModuleCat.restrictScalars φ
  let g := Spec.map (CommRingCat.ofHom φ)
  letI : IsOpenImmersion g := by dsimp [g, φ, B]; infer_instance
  letI : IsOpenImmersion j := MorphismProperty.pullback_fst _ _ (inferInstanceAs (IsOpenImmersion g))
  have hj : j.opensRange = p ⁻¹ᵁ D := by
    change (pullback.fst p g).opensRange = _
    rw [Scheme.Hom.opensRange_pullbackFst, Scheme.Hom.opensRange_localizationAway]
  have hφ : φ.Flat := RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat B (.powers a))
  obtain ⟨e, he⟩ := flatBaseChange φ hφ X F hF q
  let m := (ModuleCat.extendRestrictScalarsAdj φ).homEquiv _ _ e.hom
  have hm : IsLocalizedModule.Away a m.hom := localizedAdjoint a _ _ e
  let I := injectiveResolution F
  let J := openPullbackResolution j I
  let l := openUnitLift j I
  let K := I.cocomplex
  let T := ((Scheme.Modules.pushforward j).mapHomologicalComplex (.up ℕ)).obj J.cocomplex
  let r := D.leTop
  have hl : m = derivedMapOfLift φ j hf I J l q := (he I J).2 l (openUnitLift_comm j I)
  let topIso := Functor.mapHomologicalComplexCompIso (baseTopIso p) (.up ℕ)
  let pushIso :
      ((sectionsFunctor X).mapHomologicalComplex (.up ℕ)).obj T ≅
        (R.mapHomologicalComplex (.up ℕ)).obj
          (((sectionsFunctor Y).mapHomologicalComplex (.up ℕ)).obj J.cocomplex) :=
    Hom.isoOfComponents (fun n => (pushforwardSectionsIso φ j hf).app (J.cocomplex.X n))
      (fun i k _ => ((pushforwardSectionsIso φ j hf).hom.naturality (J.cocomplex.d i k)).symm)
  let es := I.isoRightDerivedObj (sectionsFunctor X) q
  let et := (restrictCohomologyIso φ
      (((sectionsFunctor Y).mapHomologicalComplex (.up ℕ)).obj J.cocomplex) q).symm ≪≫
    R.mapIso (J.isoRightDerivedObj (sectionsFunctor Y) q).symm
  let u := homologyMapIso (topIso.app K) q ≪≫ es.symm
  let v := homologyMapIso (topIso.app T ≪≫ pushIso) q ≪≫ et
  have hTop : evalMap p ⊤ l ≫ (topIso.app T ≪≫ pushIso).hom =
      (topIso.app K).hom ≫ sectionsComplexPullback φ j hf l := by
    change evalMap p ⊤ l ≫ (topIso.app T).hom ≫ pushIso.hom =
      (topIso.app K).hom ≫ ((sectionsFunctor X).mapHomologicalComplex (.up ℕ)).map l ≫ pushIso.hom
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ pushIso.hom) (topIso.hom.naturality l)).trans (Category.assoc _ _ _))
  have hloc : IsLocalizedModule.Away a (homologyMap (evalMap p ⊤ l) q).hom := by
    apply localized_of_square a _ m u.hom v.hom _ hm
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
    exact HomologicalComplex.Hom.isIso_of_components _
  haveI : IsIso (evalMap p D l) := by
    letI (n : ℕ) : IsIso ((evalMap p D l).f n) := by
      rw [ConcreteCategory.isIso_iff_bijective]
      have := openUnitIsoOnImage j (p ⁻¹ᵁ D) (le_of_eq hj.symm) (K.X n)
      exact ConcreteCategory.bijective_of_isIso
        ((η.app (K.X n)).val.app (op (p ⁻¹ᵁ D)))
    exact HomologicalComplex.Hom.isIso_of_components _
  have hres : IsLocalizedModule.Away a (homologyMap (evalRestriction p r K) q).hom := by
    apply localized_of_square a _ (homologyMap (evalMap p ⊤ l) q) (𝟙 _)
      (homologyMap (evalMap p D l) q ≫ inv (homologyMap (evalRestriction p r T) q))
      _ hloc
    rw [Category.id_comp, ← Category.assoc, ← homologyMap_comp]
    have hs := (NatTrans.mapHomologicalComplex (res r) (.up ℕ)).naturality
      (((directImagePresheaf p).mapHomologicalComplex (.up ℕ)).map l)
    change evalMap p ⊤ l ≫ evalRestriction p r T =
      evalRestriction p r K ≫ evalMap p D l at hs
    rw [← hs, homologyMap_comp, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  exact localized_of_square a _ (homologyMap (evalRestriction p r K) q)
    (evalResolutionIso p I ⊤ q).hom (evalResolutionIso p I D q).hom
    (evalResolutionIso_res p I r q) hres

theorem principalLocalization : principalLocalizationType.{u} := by
  intro A X p hX hp F hF q a
  letI : CompactSpace (Over.mk p).left := hX
  have : IsSeparated (Over.mk p).hom := hp
  exact restrictionLocalizes (Over.mk p) F hF a q

private abbrev baseMap {A : CommRingCat.{u}} {P Q : (Spec A).PresheafOfModules} (f : P ⟶ Q) :
    basePresheaf P ⟶ basePresheaf Q :=
  whiskerRight ((PresheafOfModules.forgetToPresheafModuleCat (op ⊤)
    (initialOpOfTerminal isTerminalTop)).map f) (topScalar A)

private abbrev basic {A : CommRingCat.{u}} (a : A) : (Spec A).Opens :=
  PrimeSpectrum.basicOpen a

private abbrev principalRes {A : CommRingCat.{u}} (P : (Spec A).PresheafOfModules) (a : A) :
    (basePresheaf P).obj (op ⊤) ⟶ (basePresheaf P).obj (op (basic a)) :=
  (basePresheaf P).map (basic a).leTop.op

private abbrev IsLocalizingPresheaf {A : CommRingCat.{u}} (P : (Spec A).PresheafOfModules) :=
  ∀ a : A, IsLocalizedModule.Away a (principalRes P a).hom

set_option backward.isDefEq.respectTransparency false in
private theorem unitsOnSmallerOpen {A : CommRingCat.{u}} (P : (Spec A).PresheafOfModules)
    {V : (Spec A).Opens} (a : A) (h : V ≤ basic a)
    (s : Submonoid.powers a) :
    IsUnit ((algebraMap A (Module.End A ((basePresheaf P).obj (op V)))) s.val) := by
  let M := (basePresheaf P).obj (op V)
  let S := Γ(Spec A, V)
  letI : Module S M := (P.obj (op V)).isModule
  letI : IsScalarTower A S M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have hu : IsUnit (algebraMap A S a) := by
    have he : ((Spec A).presheaf.map (homOfLE h).op).hom.comp
        (algebraMap A Γ(Spec A, basic a)) = algebraMap A S := by
      simp only [IsAffineOpen.algebraMap_Spec_obj, ← CommRingCat.hom_comp, Category.assoc, ← Functor.map_comp]
      rfl
    rw [← he, RingHom.comp_apply]
    exact (IsLocalization.Away.algebraMap_isUnit a).map _
  have he := (Algebra.lsmul A (A := S) A M).commutes a
  have ha : IsUnit (algebraMap A (Module.End A M) a) :=
    he ▸ hu.map (Algebra.lsmul A (A := S) A M).toRingHom
  obtain ⟨_, n, rfl⟩ := s
  simpa only [map_pow] using ha.pow n

private abbrev tildePresheaf {A : CommRingCat.{u}} (M : ModuleCat.{u} A) :=
  (Scheme.Modules.toPresheafOfModules (Spec A)).obj (AlgebraicGeometry.tilde M)

private def principalEquiv {A : CommRingCat.{u}} (P : (Spec A).PresheafOfModules)
    (hP : IsLocalizingPresheaf P) (a : A) :
    (basePresheaf (tildePresheaf ((basePresheaf P).obj (op ⊤)))).obj
      (op (basic a)) ≅ (basePresheaf P).obj (op (basic a)) := by
  have := hP a
  exact (IsLocalizedModule.linearEquiv (Submonoid.powers a)
    (tilde.toOpen ((basePresheaf P).obj (op ⊤)) (basic a)).hom
    (principalRes P a).hom).toModuleIso

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
private theorem principalEquiv_hom {A : CommRingCat.{u}} (P : (Spec A).PresheafOfModules)
    (hP : IsLocalizingPresheaf P) (a : A) :
    tilde.toOpen ((basePresheaf P).obj (op ⊤)) (basic a) ≫
      (principalEquiv P hP a).hom = principalRes P a := by
  have := hP a
  let f := tilde.toOpen ((basePresheaf P).obj (op ⊤)) (basic a)
  let g := principalRes P a
  apply ModuleCat.hom_ext
  exact LinearMap.ext fun x => IsLocalizedModule.linearEquiv_apply (Submonoid.powers a) f.hom g.hom x

set_option backward.isDefEq.respectTransparency false in
private theorem localized_morphism_ext {A : Type u} [CommRing A] (a : A)
    {M N T : ModuleCat.{u} A} (f : M ⟶ N) [IsLocalizedModule.Away a f.hom]
    (hT : ∀ s : Submonoid.powers a, IsUnit (algebraMap A (Module.End A T) s.val))
    {g h : N ⟶ T} (eq : f ≫ g = f ≫ h) : g = h := by
  apply ModuleCat.hom_ext
  exact IsLocalizedModule.ext (Submonoid.powers a) f.hom hT (congrArg ModuleCat.Hom.hom eq)

set_option backward.isDefEq.respectTransparency false in
private theorem principalEquiv_naturality {A : CommRingCat.{u}} (P : (Spec A).PresheafOfModules)
    (hP : IsLocalizingPresheaf P) {a b : A}
    (i : basic b ⟶ basic a) :
    (basePresheaf (tildePresheaf ((basePresheaf P).obj (op ⊤)))).map i.op ≫
      (principalEquiv P hP b).hom =
        (principalEquiv P hP a).hom ≫ (basePresheaf P).map i.op := by
  let M := (basePresheaf P).obj (op ⊤)
  apply localized_morphism_ext a (tilde.toOpen M (basic a))
    (unitsOnSmallerOpen P a i.le)
  change tilde.toOpen M _ ≫ ((modulesSpecToSheaf.obj (tilde M)).obj.map i.op ≫ _) = _
  rw [← Category.assoc, tilde.toOpen_res, principalEquiv_hom, ← Category.assoc, principalEquiv_hom]
  unfold principalRes
  rw [← Functor.map_comp]
  congr 1

private abbrev moduleSheafification (A : CommRingCat.{u}) :
    (Spec A).PresheafOfModules ⥤ (Spec A).Modules :=
  PresheafOfModules.sheafification.{u} (𝟙 (Spec A).ringCatSheaf.obj)

private abbrev sheafificationUnit {A : CommRingCat.{u}} (P : (Spec A).PresheafOfModules) :
    P ⟶ ((moduleSheafification A).obj P).val :=
  (PresheafOfModules.sheafificationAdjunction (𝟙 (Spec A).ringCatSheaf.obj)).unit.app P

set_option backward.isDefEq.respectTransparency false in
private def tildeToSheafification {A : CommRingCat.{u}} (P : (Spec A).PresheafOfModules) :
    AlgebraicGeometry.tilde ((basePresheaf P).obj (op ⊤)) ⟶ (moduleSheafification A).obj P :=
  (tilde.functor A).map ((baseMap (sheafificationUnit P)).app (op ⊤)) ≫
    Scheme.Modules.fromTildeΓ ((moduleSheafification A).obj P)

set_option backward.isDefEq.respectTransparency false in
private theorem tildeToSheafification_app {A : CommRingCat.{u}} (P : (Spec A).PresheafOfModules)
    (hP : IsLocalizingPresheaf P) (a : A) :
    (baseMap ((Scheme.Modules.toPresheafOfModules (Spec A)).map
      (tildeToSheafification P))).app (op (basic a)) =
        (principalEquiv P hP a).hom ≫ (baseMap (sheafificationUnit P)).app
          (op (basic a)) := by
  let U := basic a
  let Q : (Spec A).Modules := (moduleSheafification A).obj P
  let M := (basePresheaf P).obj (op ⊤)
  let f := (baseMap (sheafificationUnit P)).app (op ⊤)
  apply localized_morphism_ext a (tilde.toOpen M U) (unitsOnSmallerOpen Q.val a le_rfl)
  change tilde.toOpen M U ≫ (modulesSpecToSheaf.map
    ((tilde.functor A).map f ≫ (Scheme.Modules.fromTildeΓ Q))).hom.app (op U) = _
  rw [Functor.map_comp]
  change tilde.toOpen M U ≫ ((modulesSpecToSheaf.map (tilde.map f)).hom.app (op U) ≫
    (modulesSpecToSheaf.map (Scheme.Modules.fromTildeΓ Q)).hom.app (op U)) = _
  rw [← Category.assoc, tilde.toOpen_map_app, Category.assoc]
  have hleft : f ≫ tilde.toOpen ((basePresheaf Q.val).obj (op ⊤)) U ≫
      (modulesSpecToSheaf.map Q.fromTildeΓ).hom.app (op U) =
      f ≫ (basePresheaf Q.val).map U.leTop.op :=
    congrArg (f ≫ ·) (Scheme.Modules.toOpen_fromTildeΓ_app Q U)
  have hright : tilde.toOpen M U ≫ (principalEquiv P hP a).hom ≫
      (baseMap (sheafificationUnit P)).app (op U) =
      principalRes P a ≫ (baseMap (sheafificationUnit P)).app (op U) :=
    (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (baseMap (sheafificationUnit P)).app (op U))
        (principalEquiv_hom P hP a))
  exact hleft.trans (((baseMap (sheafificationUnit P)).naturality U.leTop.op).symm.trans
    hright.symm)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 500000 in
private theorem isIso_tildeToSheafification {A : CommRingCat.{u}} (P : (Spec A).PresheafOfModules)
    (hP : IsLocalizingPresheaf P) : IsIso (tildeToSheafification P) := by
  let X := (Spec A : TopCat)
  let J := Opens.grothendieckTopology X
  letI : HasWeakSheafify J AddCommGrpCat.{u} := inferInstanceAs
    (HasWeakSheafify (Opens.grothendieckTopology (Spec A : TopCat)) AddCommGrpCat.{u})
  letI : J.WEqualsLocallyBijective AddCommGrpCat.{u} := inferInstanceAs
    ((Opens.grothendieckTopology (Spec A : TopCat)).WEqualsLocallyBijective AddCommGrpCat.{u})
  let S := SheafOfModules.toSheaf.{u} (Spec A).ringCatSheaf
  haveI : S.ReflectsIsomorphisms := inferInstanceAs
    (SheafOfModules.toSheaf.{u} (Spec A).ringCatSheaf).ReflectsIsomorphisms
  let G := (S.map (tildeToSheafification P))
  let F := G.hom
  let H := (S.obj (AlgebraicGeometry.tilde ((basePresheaf P).obj (op ⊤)))).obj
  let U := (PresheafOfModules.toPresheaf (Spec A).ringCatSheaf.obj).map (sheafificationUnit P)
  let c := principalEquiv P hP
  have hU : U = CategoryTheory.toSheafify J P.presheaf :=
    PresheafOfModules.toPresheaf_map_sheafificationAdjunction_unit_app _ _
  have hW : J.W U := by
    rw [hU]
    exact J.W_toSheafify P.presheaf
  haveI : Presheaf.IsLocallyInjective J U := hW.isLocallyInjective
  haveI : Presheaf.IsLocallySurjective J U := hW.isLocallySurjective
  have basis {V : (Spec A).Opens} {x : Spec A} (hx : x ∈ V) :
      ∃ a : A, x ∈ basic a ∧ basic a ≤ V := by
    obtain ⟨_, ⟨a, rfl⟩, ha, haV⟩ := Opens.isBasis_iff_nbhd.mp
      (PrimeSpectrum.isBasis_basic_opens (R := A)) hx
    exact ⟨a, ha, haV⟩
  have app_eq (a : A) (z : (modulesSpecToSheaf.obj
      (AlgebraicGeometry.tilde ((basePresheaf P).obj (op ⊤)))).obj.obj
        (op (basic a))) :
      F.app (op (basic a)) z =
        U.app (op (basic a)) ((c a).hom z) :=
    ConcreteCategory.congr_hom (tildeToSheafification_app P hP a) z
  haveI : Sheaf.IsLocallySurjective G := by
    show Presheaf.IsLocallySurjective J F
    constructor
    intro W s x hx
    obtain ⟨V, i, hi, hxV⟩ := Presheaf.imageSieve_mem J U s x hx
    obtain ⟨a, hxD, hDV⟩ := basis hxV
    let k := homOfLE hDV
    have hk := (Presheaf.imageSieve U s).downward_closed hi k
    obtain ⟨z, hz⟩ := hk
    obtain ⟨y, hy⟩ := ConcreteCategory.bijective_of_isIso (c a).hom |>.surjective z
    refine ⟨basic a, k ≫ i, ⟨y, ?_⟩, hxD⟩
    exact (app_eq a y).trans ((congrArg _ hy).trans hz)
  haveI : Sheaf.IsLocallyInjective G := by
    show Presheaf.IsLocallyInjective J F
    constructor
    intro W s t hst x hx
    obtain ⟨a, hxD, hDW⟩ := basis hx
    let D := basic a
    let k : D ⟶ W.unop := homOfLE hDW
    let s' := (c a).hom (H.map k.op s)
    let t' := (c a).hom (H.map k.op t)
    have hst' : U.app (op D) s' = U.app (op D) t' := by
      dsimp only [s', t']
      rw [← app_eq a, ← app_eq a,
        NatTrans.naturality_apply F, NatTrans.naturality_apply F, hst]
    obtain ⟨V, i, hi, hxV⟩ := Presheaf.equalizerSieve_mem J U s' t' hst' x hxD
    obtain ⟨b, hxE, hEV⟩ := basis hxV
    let E := basic b
    let m : E ⟶ V := homOfLE hEV
    have h := (Presheaf.equalizerSieve s' t').downward_closed hi m
    refine ⟨E, m ≫ i ≫ k, ?_, hxE⟩
    change H.map ((m ≫ i) ≫ k).op s = H.map ((m ≫ i) ≫ k).op t
    rw [op_comp, H.map_comp]
    apply (ConcreteCategory.bijective_of_isIso (c b).hom).injective
    have hn (z : (modulesSpecToSheaf.obj (AlgebraicGeometry.tilde
        ((basePresheaf P).obj (op ⊤)))).obj.obj (op D)) :
        (c b).hom (H.map (m ≫ i).op z) =
          P.presheaf.map (m ≫ i).op ((c a).hom z) :=
      ConcreteCategory.congr_hom (principalEquiv_naturality P hP (m ≫ i)) z
    change P.presheaf.map (m ≫ i).op s' = P.presheaf.map (m ≫ i).op t' at h
    exact (hn (H.map k.op s)).trans (h.trans (hn (H.map k.op t)).symm)
  letI : IsIso G := (Sheaf.isLocallyBijective_iff_isIso G).1 ⟨inferInstance, inferInstance⟩
  exact isIso_of_reflects_iso _ S

theorem associatedHigherDirectImage : associatedHigherDirectImageType.{u} := by
  intro A X p hX hp F hF q
  let P := localCohomology p F q
  have hIso : IsIso (tildeToSheafification P) :=
    isIso_tildeToSheafification P (fun a => principalLocalization p F hF q a)
  exact ⟨(tilde.functor A).mapIso (globalEvaluationIso p F q).symm ≪≫
    @asIso _ _ _ _ (tildeToSheafification P) hIso ≪≫ (localSheafificationIso p q).app F⟩

end SchemeFoundations.SeparatedCohomologyLocalization

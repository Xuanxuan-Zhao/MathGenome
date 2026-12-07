import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.AffineRegularImmersionKoszulModel
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RegularKoszulResolution
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineModuleOperations
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedSheafHomLocalizedModels
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedSheafHomResolutions
import Batteries.Tactic.OpenPrivate

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry ZeroObject
open AdvCommAlg.Koszul AdvCommAlg.Koszul.SelfDuality
open SchemeFoundations.LineBundleSpecs (unit internalHom homToSheaf HomOn IsFiniteLocallyFree)
open Specs.SchemeFoundations.ConormalAffineSections (sectionModule chartSections quotientRingIso)
open Specs.SchemeFoundations.DerivedSheafHom
open Specs.SchemeFoundations.AffineRegularImmersionKoszulModel
open HomologicalComplex

universe u

namespace SchemeFoundations.AffineRegularImmersionKoszulModel

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 750000
set_option maxRecDepth 1500
set_option linter.style.haveILetI false

variable {Z X : Scheme.{u}} {i : Z ⟶ X} {U : X.affineOpens}

open private chartSectionsIso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineModuleOperations

private abbrev linearChartSections (U : X.affineOpens) (N : X.Modules) :
    moduleSpecΓFunctor.obj ((restrict U).obj N) ≅ sectionModule N U.1 :=
  chartSectionsIso U.2 |>.app N

private lemma linearChartSections_apply (U : X.affineOpens) (N : X.Modules)
    (s : Γ((restrict U).obj N, ⊤)) :
    (linearChartSections U N).hom s = (chartSections U N).hom s := rfl

private lemma toOpen_map_apply {R : CommRingCat.{u}} {M N : ModuleCat R} (f : M ⟶ N)
    (V : (Spec R).Opens) (m : M) :
    (tilde.map f).app V (tilde.toOpen M V m) = tilde.toOpen N V (f m) := by
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (tilde.toOpen_map_app f V)) m

private lemma fromTildeΓ_top {R : CommRingCat.{u}} (M : (Spec R).Modules)
    (m : moduleSpecΓFunctor.obj M) :
    M.fromTildeΓ.app ⊤ (tilde.toOpen _ ⊤ m) = m := by
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    ((tilde.adjunction (R := R)).right_triangle_components M)) m

private def chartTilde (U : X.affineOpens) (N : X.Modules)
    [IsIso ((restrict U).obj N).fromTildeΓ] :
    tilde (sectionModule N U.1) ≅ (restrict U).obj N :=
  (tilde.functor (A U)).mapIso (linearChartSections U N).symm ≪≫
    asIso ((restrict U).obj N).fromTildeΓ

private lemma chartTilde_formula (U : X.affineOpens) (N : X.Modules)
    [IsIso ((restrict U).obj N).fromTildeΓ] (m : Γ(N, U.1)) :
    (chartSections U N).hom ((chartTilde U N).hom.app ⊤ (tilde.toOpen _ ⊤ m)) = m := by
  rw [← linearChartSections_apply]
  change (linearChartSections U N).hom
    (((restrict U).obj N).fromTildeΓ.app ⊤
      ((tilde.map (linearChartSections U N).inv).app ⊤ (tilde.toOpen _ ⊤ m))) = m
  rw [toOpen_map_apply]
  exact (congrArg (fun y : moduleSpecΓFunctor.obj ((restrict U).obj N) =>
    (linearChartSections U N).hom y)
    (fromTildeΓ_top ((restrict U).obj N) ((linearChartSections U N).inv m))).trans
      (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (linearChartSections U N).inv_hom_id) m)

private lemma closedUnitQuasicoherent (i : Z ⟶ X) [IsClosedImmersion i] (U : X.affineOpens) :
    ((restrict U).obj (closedUnit i)).IsQuasicoherent := by
  obtain ⟨_, _, p, _⟩ := AffineModuleOperations.affine_chart_comparison i U.2
  let V := U.2.preimage i
  let f := Scheme.Modules.pushforward (Spec.map (i.app U.1))
  let e := p.app (unit Z) ≪≫ f.mapIso (Scheme.Modules.restrictUnitIso V.fromSpec)
  let j := (f.mapIso (tildeSelf (R := Γ(Z, i ⁻¹ᵁ U.1)))).symm
  haveI : IsIso (f.obj (tilde (ModuleCat.of Γ(Z, i ⁻¹ᵁ U.1) Γ(Z, i ⁻¹ᵁ U.1)))).fromTildeΓ :=
    isIso_fromTildeΓ_pushforward (i.app U.1) _
  have h := (isQuasicoherent_iff_isIso_fromTildeΓ
    (f.obj (tilde (ModuleCat.of Γ(Z, i ⁻¹ᵁ U.1) Γ(Z, i ⁻¹ᵁ U.1))))).mpr inferInstance
  exact (SheafOfModules.isQuasicoherent (chart U).ringCatSheaf).prop_of_iso (e ≪≫ j).symm h

private def quotientSections (i : Z ⟶ X) [IsClosedImmersion i] (U : X.affineOpens)
    (B : Presentation i U) :
    ModuleCat.of (A U) (A U ⧸ listIdeal B.generators) ≅ sectionModule (closedUnit i) U.1 := by
  have h : listIdeal B.generators = RingHom.ker (i.app U.1).hom :=
    (RegularKoszulResolution.generatedIdeal B.generators).trans B.ideal_eq
  let e : (A U ⧸ listIdeal B.generators) ≃+* Γ(Z, i ⁻¹ᵁ U.1) :=
    (Ideal.quotEquivOfEq h).trans (quotientRingIso i U)
  let l : (A U ⧸ listIdeal B.generators) →ₗ[A U]
      (sectionModule (closedUnit i) U.1 : Type u) :=
    { toFun := fun x => e x
      map_add' := e.map_add
      map_smul' := fun r y => by
        change e (Ideal.Quotient.mk _ r * y) = i.app U.1 r * e y
        rw [map_mul]
        rfl }
  let k : ModuleCat.of (A U) (A U ⧸ listIdeal B.generators) ⟶ sectionModule (closedUnit i) U.1 :=
    @ModuleCat.ofHom (A U) _ _ _ _ _ _ (sectionModule (closedUnit i) U.1).isModule l
  haveI : IsIso k := (ConcreteCategory.isIso_iff_bijective k).mpr e.bijective
  exact asIso k

private lemma quotientSections_formula (i : Z ⟶ X) [IsClosedImmersion i] (U : X.affineOpens)
    (B : Presentation i U) (r : A U) :
    (quotientSections i U B).hom (Ideal.Quotient.mk _ r) =
      (show Γ(closedUnit i, U.1) from i.app U.1 r) := rfl

private lemma tildeExact (R : CommRingCat.{u}) :
    (tilde.functor R).PreservesHomology := by
  obtain ⟨h₁, h₂⟩ := DerivedFormalization.AffineModuleSheaves.tilde_exact R
  have h : PreservesFiniteLimits (tilde.functor R) ∧ PreservesFiniteColimits (tilde.functor R) :=
    ⟨h₁, h₂⟩
  exact ((tilde.functor R).exact_tfae.out 4 3).mp h

private def freeTildeIso {R : CommRingCat.{u}} (M : ModuleCat R)
    [Module.Free R M] [Module.Finite R M] :
    Σ n : ℕ, tilde M ≅ SheafOfModules.free (R := (Spec R).ringCatSheaf) (ULift.{u} (Fin n)) := by
  classical
  let b := Module.Free.chooseBasis R M
  letI : Fintype (Module.Free.ChooseBasisIndex R M) := Fintype.ofFinite _
  let e := (Fintype.equivFin (Module.Free.ChooseBasisIndex R M)).trans Equiv.ulift.symm
  exact ⟨_, (tilde.functor R).mapIso (b.reindex e).repr.toModuleIso ≪≫ tildeFinsupp _⟩

private lemma locallyFreeOfFreeIso {Y : Scheme.{u}} {M : Y.Modules} (n : ℕ)
    (e : M ≅ SheafOfModules.free (R := Y.ringCatSheaf) (ULift.{u} (Fin n))) :
    IsFiniteLocallyFree M := by
  intro y
  refine ⟨⊤, trivial, n, ⟨(Scheme.Modules.restrictFunctor _).mapIso e ≪≫ ?_⟩⟩
  let j := (⊤ : Y.Opens).ι
  let F := Scheme.Modules.restrictFunctor j
  letI : PreservesColimitsOfSize.{u, u} F :=
    (Scheme.Modules.restrictAdjunction j).leftAdjoint_preservesColimits
  exact (SheafOfModules.mapFreeIso F (ULift.{u} (Fin n))
    (Scheme.Modules.restrictUnitIso j).symm).symm

private lemma locallyFreeOfZero {Y : Scheme.{u}} {M : Y.Modules} (h : IsZero M) :
    IsFiniteLocallyFree M := by
  apply locallyFreeOfFreeIso 0
  apply h.iso
  apply (IsZero.iff_id_eq_zero _).mpr
  apply Cofan.IsColimit.hom_ext (SheafOfModules.isColimitFreeCofan (R := Y.ringCatSheaf) _)
  intro j
  exact Fin.elim0 j.down

private instance restrictAdditive {Y W : Scheme.{u}} (f : Y ⟶ W) [IsOpenImmersion f] :
    (Scheme.Modules.restrictFunctor f).Additive where
  map_add := by intros; ext V s; rfl

theorem augmentation : augmentationType.{u} := by
  intro Z X i hi U B
  set x := B.generators
  let M := ModuleCat.of (A U) (A U ⧸ listIdeal x)
  obtain ⟨π, hπ₀, hπ, hf, hlength, _⟩ :=
    RegularKoszulResolution.finiteFreeResolution x B.regular
  let e := ComplexShape.embeddingDownNat
  let F := tilde.functor (A U)
  let L := (F.mapHomologicalComplex (.down ℕ)).obj (listComplex x)
  letI := tildeExact (A U)
  letI := closedUnitQuasicoherent i U
  let q : tilde M ≅ (restrict U).obj (closedUnit i) :=
    F.mapIso (quotientSections i U B) ≪≫ chartTilde U (closedUnit i)
  let k : L.extend e ⟶ (single ((chart U).Modules) (.up ℤ) 0).obj (tilde M) :=
    extendMap ((F.mapHomologicalComplex (.down ℕ)).map π) e ≫
      extendMap ((singleMapHomologicalComplex F (.down ℕ) 0).hom.app M) e ≫
        (extendSingleIso e (tilde M) 0 0 rfl).hom
  let t := (singleMapHomologicalComplex (restrict U) (.up ℤ) 0).app (closedUnit i)
  let a := k ≫ (single _ (.up ℤ) 0).map q.hom ≫ t.inv
  refine ⟨⟨q, ?_, a, ?_, ?_, ?_, ?_⟩⟩
  · intro r
    let d := quotientSections i U B
    let y := Ideal.Quotient.mk (listIdeal x) r
    have eq₁ := toOpen_map_apply d.hom (⊤ : (chart U).Opens) y
    have eq₂ := chartTilde_formula U (closedUnit i) (d.hom y)
    have eq₃ := quotientSections_formula i U B r
    exact (congrArg (fun z : Γ(tilde (sectionModule (closedUnit i) U.1), ⊤) =>
      (chartSections U (closedUnit i)).hom ((chartTilde U (closedUnit i)).hom.app ⊤ z))
      eq₁).trans (eq₂.trans eq₃)
  · have he : e.f 0 = 0 := rfl
    dsimp only [a, k, HomologicalComplex.comp_f]
    simp only [extendMap_f _ e he, extendSingleIso_hom_f, single_map_f_self, Category.assoc,
      Iso.inv_hom_id_assoc, hπ₀, Functor.mapHomologicalComplex_map_f,
      ChainComplex.single₀, Functor.comp_obj]
    simp [t, singleMapHomologicalComplex, singleObjXSelf, singleObjXIsoOfEq]
    let V₀ := (single (chart U).Modules (.down ℕ) 0).obj (tilde M)
    have hc : (V₀.extendXIso e he).inv ≫ (V₀.extendXIso e he).hom ≫ q.hom = q.hom :=
      Iso.inv_hom_id_assoc _ _
    exact congrArg (fun k => (L.extendXIso e he).hom ≫ tilde.map (augmentationZero x) ≫ k) hc
  · letI : QuasiIso π := hπ
    dsimp [a, k]
    infer_instance
  · constructor
    · refine ⟨-(x.length : ℤ), (CochainComplex.isStrictlyGE_iff _ _).mpr ?_⟩
      intro p hp
      have he : e.f p.natAbs = p := by simp only [e, ComplexShape.embeddingDownNat_f]; omega
      exact (F.map_isZero (hlength p.natAbs (by omega))).of_iso (L.extendXIso e he)
    · refine ⟨0, (CochainComplex.isStrictlyLE_iff _ _).mpr ?_⟩
      intro p hp
      exact isZero_extend_X L e p (fun j hj => by simp [e] at hj; omega)
  · intro p
    by_cases hp : ∃ j, e.f j = p
    · obtain ⟨j, hj⟩ := hp
      letI := (hf j).1
      letI := (hf j).2
      obtain ⟨n, h⟩ := freeTildeIso ((listComplex x).X j)
      exact locallyFreeOfFreeIso n (L.extendXIso e hj ≪≫ h)
    · exact locallyFreeOfZero (isZero_extend_X L e p (fun j hj => hp ⟨j, hj⟩))


private instance restrictEquivalence {Y W : Scheme.{u}} (e : Y ≅ W) :
    (Scheme.Modules.restrictFunctor e.hom).IsEquivalence := by
  let j := Scheme.Modules.restrictFunctor e.hom
  let k := Scheme.Modules.restrictFunctor e.inv
  let η : 𝟭 W.Modules ≅ j ⋙ k := (Scheme.Modules.restrictFunctorId (X := W)).symm ≪≫
    Scheme.Modules.restrictFunctorCongr e.inv_hom_id.symm ≪≫
    Scheme.Modules.restrictFunctorComp e.inv e.hom
  let ε : k ⋙ j ≅ 𝟭 Y.Modules := (Scheme.Modules.restrictFunctorComp e.hom e.inv).symm ≪≫
    Scheme.Modules.restrictFunctorCongr e.hom_inv_id ≪≫ Scheme.Modules.restrictFunctorId
  exact (CategoryTheory.Equivalence.mk j k η ε).isEquivalence_functor

private def chartFactor (U : X.affineOpens) :
    restrict U ≅ onOpen U.1 ⋙ Scheme.Modules.restrictFunctor U.2.isoSpec.inv :=
  Scheme.Modules.restrictFunctorCongr (IsAffineOpen.isoSpec_inv_ι U.2).symm ≪≫
    Scheme.Modules.restrictFunctorComp U.2.isoSpec.inv U.1.ι

private instance chartRightAdjoint (U : X.affineOpens) : (restrict U).IsRightAdjoint := by
  let G := AdvancedHomologicalAlgebra.SheafTheory.restriction X.ringCatSheaf U.1
  let h : G ≅ onOpen U.1 := Scheme.Modules.overFunctorEquiv U.1
  letI : (onOpen U.1).IsRightAdjoint :=
    ⟨_, ⟨(Adjunction.ofIsRightAdjoint G).ofNatIsoRight h⟩⟩
  letI : (Scheme.Modules.restrictFunctor U.2.isoSpec.inv).IsEquivalence :=
    restrictEquivalence U.2.isoSpec.symm
  exact ⟨_, ⟨(Adjunction.ofIsRightAdjoint
    (onOpen U.1 ⋙ Scheme.Modules.restrictFunctor U.2.isoSpec.inv)).ofNatIsoRight
      (chartFactor U).symm⟩⟩

private instance (U : X.affineOpens) : (restrict U).PreservesHomology :=
  ((restrict U).exact_tfae.out 4 3).mp
    (show PreservesFiniteLimits (restrict U) ∧ PreservesFiniteColimits (restrict U) from
      ⟨inferInstance, inferInstance⟩)

private lemma chartInjective (U : X.affineOpens) (J : X.Modules) (h : Injective J) :
    Injective ((restrict U).obj J) := by
  letI : (Scheme.Modules.restrictFunctor U.2.isoSpec.inv).IsEquivalence :=
    restrictEquivalence U.2.isoSpec.symm
  exact Injective.of_iso ((chartFactor U).app J).symm
    ((Scheme.Modules.restrictFunctor U.2.isoSpec.inv).injective_obj_of_injective
      (DerivedSchemeSections.openRestrictionInjective U.1 J h))

private abbrev smallMaps (H : InternalMaps.{u}) :
    Specs.SchemeFoundations.DerivedSheafHomResolutions.InternalMaps.{u} := ⟨H.map, H.app⟩

open private presheaf_map hom_map_zero_left hom_map_zero_right hom_map_id hom_map_comp
  hom_zero_source coefficientCongr biproductComparison freeBiproduct from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedSheafHomResolutions
open private restrictPresheaf restrictHomPresheafIso homPresheafMap homOn_ext
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open SchemeFoundations.LineBundleSpecs (homPresheaf AdditiveHomOn)
open CochainComplex.HomComplex (Triplet)

private def restrictedHom (U : X.affineOpens) (P Q : X.Modules) :
    (restrict U).obj (internalHom P Q) ≅ internalHom ((restrict U).obj P) ((restrict U).obj Q) := by
  letI := LineBundles.homSections X P Q
  letI := LineBundles.homSections (chart U) ((restrict U).obj P) ((restrict U).obj Q)
  exact (SheafOfModules.fullyFaithfulForget (chart U).ringCatSheaf).preimageIso
    (((restrictPresheaf U.2.fromSpec).mapIso (asIso (homToSheaf P Q))).symm ≪≫
      restrictHomPresheafIso U.2.fromSpec P Q ≪≫ asIso (homToSheaf _ _))

@[reassoc] private lemma restrictedHom_natural (H : InternalMaps.{u}) (U : X.affineOpens)
    {P P' Q Q' : X.Modules} (a : P' ⟶ P) (b : Q ⟶ Q') :
    (restrict U).map (H.map a b) ≫ (restrictedHom U P' Q').hom =
      (restrictedHom U P Q).hom ≫ H.map ((restrict U).map a) ((restrict U).map b) := by
  let J := restrict U
  let R := restrictPresheaf U.2.fromSpec
  letI := LineBundles.homSections X P Q
  letI := LineBundles.homSections X P' Q'
  letI := LineBundles.homSections (chart U) (J.obj P) (J.obj Q)
  letI := LineBundles.homSections (chart U) (J.obj P') (J.obj Q')
  have h :
      R.map (homPresheafMap a b) ≫ (restrictHomPresheafIso U.2.fromSpec P' Q').hom =
        (restrictHomPresheafIso U.2.fromSpec P Q).hom ≫
          homPresheafMap (J.map a) (J.map b) := by
    ext V v
    apply homOn_ext
    intro W x
    rfl
  apply (SheafOfModules.forget (chart U).ringCatSheaf).map_injective
  apply (cancel_epi (R.map (homToSheaf P Q))).mp
  change R.map (homToSheaf P Q) ≫
      (R.map (H.map a b).val ≫ R.map (inv (homToSheaf P' Q')) ≫
        (restrictHomPresheafIso U.2.fromSpec P' Q').hom ≫ homToSheaf _ _) =
    R.map (homToSheaf P Q) ≫
      (R.map (inv (homToSheaf P Q)) ≫ (restrictHomPresheafIso U.2.fromSpec P Q).hom ≫
        homToSheaf _ _ ≫ (H.map (J.map a) (J.map b)).val)
  have hL : (R.map (homToSheaf P Q) ≫ R.map (H.map a b).val) ≫
      R.map (inv (homToSheaf P' Q')) = R.map (homPresheafMap a b) := by
    rw [← R.map_comp, presheaf_map (smallMaps H), ← R.map_comp, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id]
  have hR : R.map (homToSheaf P Q) ≫ R.map (inv (homToSheaf P Q)) = 𝟙 _ := by
    rw [← R.map_comp, IsIso.hom_inv_id, R.map_id]
  rw [← Category.assoc, ← Category.assoc (R.map (homToSheaf P Q)), ← Category.assoc,
    hL, hR, Category.id_comp]
  rw [← Category.assoc (restrictHomPresheafIso U.2.fromSpec P Q).hom, Category.assoc,
    presheaf_map (smallMaps H) (J.map a) (J.map b), reassoc_of% h]

private abbrev projection {Y : Scheme.{u}} {H : InternalMaps.{u}} (S : SignedModel H)
    (P Q : Complex Y) (r : ℤ) (t : Triplet r) :
    (totalObj S P Q).X r ⟶ internalHom (P.X t.p) (Q.X t.q) :=
  (S.degreeIso P Q r).hom ≫ Pi.π _ t

private lemma projection_ext {Y : Scheme.{u}} {H : InternalMaps.{u}} (S : SignedModel H)
    (P Q : Complex Y) (r : ℤ) {T : Y.Modules}
    (a b : T ⟶ (totalObj S P Q).X r)
    (h : ∀ t, a ≫ projection S P Q r t = b ≫ projection S P Q r t) : a = b := by
  apply (cancel_mono (S.degreeIso P Q r).hom).mp
  apply Pi.hom_ext
  simpa only [Category.assoc] using h

private def restrictTotalDegree {H : InternalMaps.{u}} (S : SignedModel H)
    (U : X.affineOpens) (P Q : Complex X) (r : ℤ) :
    (restrict U).obj ((totalObj S P Q).X r) ≅
      (totalObj S ((restrictComplex U).obj P) ((restrictComplex U).obj Q)).X r := by
  let J := restrict U
  let P' := (restrictComplex U).obj P
  let Q' := (restrictComplex U).obj Q
  let f : Triplet r → X.Modules := fun t => internalHom (P.X t.p) (Q.X t.q)
  let g : Triplet r → (chart U).Modules := fun t => internalHom (P'.X t.p) (Q'.X t.q)
  let e₁ : J.obj ((totalObj S P Q).X r) ≅ J.obj (∏ᶜ f) := J.mapIso (S.degreeIso P Q r)
  let e₂ := PreservesProduct.iso J f
  let e₃ : (∏ᶜ fun t : Triplet r => J.obj (f t)) ≅ ∏ᶜ g :=
    Pi.mapIso (fun t => restrictedHom U (P.X t.p) (Q.X t.q))
  let e₄ : (∏ᶜ g) ≅ (totalObj S P' Q').X r := (S.degreeIso P' Q' r).symm
  exact e₁ ≪≫ e₂ ≪≫ e₃ ≪≫ e₄

@[reassoc] private lemma restrictTotalDegree_projection {H : InternalMaps.{u}}
    (S : SignedModel H) (U : X.affineOpens) (P Q : Complex X) (r : ℤ) (t : Triplet r) :
    (restrictTotalDegree S U P Q r).hom ≫
        projection S ((restrictComplex U).obj P) ((restrictComplex U).obj Q) r t =
      (restrict U).map (projection S P Q r t) ≫ (restrictedHom U (P.X t.p) (Q.X t.q)).hom := by
  simp [restrictTotalDegree, PreservesProduct.iso_hom, Functor.map_comp]

private def restrictTotal {H : InternalMaps.{u}} (S : SignedModel H)
    (U : X.affineOpens) (P Q : Complex X) :
    (restrictComplex U).obj (totalObj S P Q) ≅
      totalObj S ((restrictComplex U).obj P) ((restrictComplex U).obj Q) := by
  refine Hom.isoOfComponents (restrictTotalDegree S U P Q) ?_
  intro r s hrs
  have h : r + 1 = s := hrs
  apply projection_ext
  rintro ⟨p, q, hpq⟩
  let J := restrict U
  let P' := (restrictComplex U).obj P
  let Q' := (restrictComplex U).obj Q
  let t : Triplet s := ⟨p,q,hpq⟩
  change ((restrictTotalDegree S U P Q r).hom ≫ (totalObj S P' Q').d r s) ≫
      projection S P' Q' s t =
    (J.map ((totalObj S P Q).d r s) ≫ (restrictTotalDegree S U P Q s).hom) ≫
      projection S P' Q' s t
  rw [Category.assoc, Category.assoc]
  erw [restrictTotalDegree_projection S U P Q s t, ← J.map_comp_assoc]
  have hd := S.differential P Q r s h p q hpq
  have hd' := S.differential P' Q' r s h p q hpq
  erw [hd, hd']
  simp only [Preadditive.comp_add, Linear.comp_units_smul, J.map_add, J.map_units_smul,
    Preadditive.add_comp,
    Linear.units_smul_comp]
  have hp (u : Triplet r) (v : Triplet s)
      (a : P.X v.p ⟶ P.X u.p) (b : Q.X u.q ⟶ Q.X v.q) :
      (restrictTotalDegree S U P Q r).hom ≫ projection S P' Q' r u ≫ H.map (J.map a) (J.map b) =
        J.map (projection S P Q r u ≫ H.map a b) ≫ (restrictedHom U (P.X v.p) (Q.X v.q)).hom := by
    erw [restrictTotalDegree_projection_assoc S U P Q r u, ← restrictedHom_natural H U a b,
      ← J.map_comp_assoc]
  have hp₁ := hp ⟨p, p+r, rfl⟩ t (𝟙 (P.X p)) (Q.d (p+r) q)
  have hp₂ := hp ⟨p+1, q, by omega⟩ t (P.d p (p+1)) (𝟙 (Q.X q))
  rw [J.map_id] at hp₁ hp₂
  exact congrArg₂ (· + ·) hp₁ (congrArg (s.negOnePow • ·) hp₂)

theorem resolutionComparison : resolutionComparisonType.{u} := by
  intro Z X i U B a H S N I ρ hρ
  let J := restrict U
  let T := restrictComplex U
  let C := chart U
  let b := (singleMapHomologicalComplex J (.up ℤ) 0).inv.app N ≫ T.map ρ
  haveI : QuasiIso ρ := hρ
  haveI : QuasiIso b := by dsimp [b, T, J]; infer_instance
  have hI : injectivePlus C (T.obj I.obj) := by
    refine ⟨?_, fun p => chartInjective U _ (I.property.2 p)⟩
    obtain ⟨n, hn⟩ := I.property.1
    letI := hn
    exact ⟨n, inferInstance⟩
  let JI : InjectiveComplex C := ⟨T.obj I.obj, hI⟩
  let K : BoundedComplex C := ⟨koszul B, a.bounded⟩
  let S' : Specs.SchemeFoundations.DerivedSheafHomResolutions.SignedModel (smallMaps H) :=
    ⟨S.total, S.degreeIso, S.differential, S.map_degree⟩
  let E : Specs.SchemeFoundations.DerivedSheafHomLocalizedModels.SectionModel (S.total C) :=
    ⟨S.sectionIso, S.section_naturality⟩
  refine ⟨⟨b, ?_, DerivedSheafHom.LocalizedModels.sourceComparison E a.map JI a.quasiIso,
    DerivedSheafHom.Resolutions.locallyFreePostcomposition (smallMaps H) S' C K.obj _ JI.obj b
      a.bounded.1 a.bounded.2 a.locallyFree inferInstance,
    restrictTotal S U _ _⟩⟩
  simp [b, singleMapHomologicalComplex, singleObjXSelf, singleObjXIsoOfEq, T, J]
  symm
  exact (congrArg (fun f => f ≫ J.map (ρ.f 0)) (J.map_id _)).trans (Category.id_comp _)


section TopQuotient

open scoped TensorProduct
open private oriented_boundaries_iff cochainWindow
  from MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.Koszul.SelfDuality

private def evalTop {R : Type u} [CommRing R] (M : Type u) [AddCommGroup M] [Module R M]
    (x : List R) : (determinantLine x →ₗ[R] M) ≃ₗ[R] M :=
  (LinearEquiv.congrLeft M R (orientation x)).trans (LinearMap.ringLmapEquivSelf R R M)

private lemma evalTop_apply {R : Type u} [CommRing R] (M : Type u) [AddCommGroup M] [Module R M]
    (x : List R) (f : determinantLine x →ₗ[R] M) :
    evalTop M x f = f ((orientation x).symm 1) := rfl

private lemma evalTop_oriented {R : Type u} [CommRing R] (M : Type u)
    [AddCommGroup M] [Module R M] (x : List R) (z : (coefficientComplex M x).X 0) :
    evalTop M x (orientedDegreeEquiv M x x.length 0 (Nat.add_zero _) z) =
      dualitySign R x.length • coefficientZeroEquiv M x z := by
  have h (a : ⋀[R]^0 (Fin x.length → R)) :
      scalarWedge x x.length 0 (Nat.add_zero _) ((orientation x).symm 1) a =
        exteriorPower.zeroEquiv R _ a := by
    let e := exteriorPower.zeroEquiv R (Fin x.length → R)
    let w := (orientation x).symm 1
    have hw : topWedge x x.length 0 (Nat.add_zero _) w (e.symm 1) = w := by
      apply Subtype.ext
      rw [topWedge_coe]
      have he : e.symm 1 = exteriorPower.ιMulti R 0 (fun i => Fin.elim0 i) :=
        e.injective (by simp [e])
      rw [he]
      simp [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_zero_apply]
    have ha : a = e a • e.symm 1 := e.injective (by simp)
    change orientation x (topWedge x x.length 0 (Nat.add_zero _) w a) = e a
    nth_rw 1 [ha]
    simp [hw, w]
  induction z using TensorProduct.inductionOn with
  | tmul a m => simp [evalTop_apply, h]
  | add z y hz hy => simp [map_add, smul_add, hz, hy]

private lemma topBoundary {R : Type u} [CommRing R] (M : Type u)
    [AddCommGroup M] [Module R M] (x : List R) :
    ((LinearMap.range ((cochainComplex M x).sc x.length).f.hom).map
      (evalTop M x).toLinearMap) = listSubmodule M x := by
  let q := x.length
  let K := cochainComplex M x
  let C := coefficientComplex M x
  let e := orientedDegreeEquiv M x q 0 (Nat.add_zero _)
  have hprev : (ComplexShape.up ℕ).prev q = q - 1 := by
    cases q with
    | zero => exact ComplexShape.prev_eq_self' _ _ (by intro j h; change j+1=0 at h; omega)
    | succ n => exact ComplexShape.prev_eq' _ rfl
  let I := listSubmodule M x
  have hI : LinearMap.range ((coefficientZeroEquiv M x).toLinearMap.comp
      (C.d 1 0).hom) = I := degreeZeroBoundary_range M x
  ext m
  rw [Submodule.mem_map_equiv]
  let z := e.symm ((evalTop M x).symm m)
  have hz : evalTop M x (e z) = m := by simp [z]
  have he : (evalTop M x).symm m = e z := by simp [z]
  rw [he]
  change e z ∈ LinearMap.range (K.d ((ComplexShape.up ℕ).prev q) q).hom ↔ m ∈ I
  rw [hprev]
  change e z ∈ LinearMap.range (cochainWindow M x q).f.hom ↔ m ∈ I
  rw [← oriented_boundaries_iff M x q 0 (Nat.add_zero _) z]
  change z ∈ LinearMap.range (C.d 1 0).hom ↔ m ∈ I
  have hs : IsUnit (dualitySign R q) := (isUnit_neg_one : IsUnit (-1 : R)).pow _
  rw [← hz, evalTop_oriented, Submodule.smul_mem_iff_of_isUnit _ hs]
  rw [← hI, LinearMap.range_comp, Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]

private def algebraicTopQuotient (B : Presentation i U) (N : X.Modules) :
    (cochainComplex Γ(N, U.1) B.generators).opcycles B.generators.length ≅
      coefficientQuotient B N :=
  let K := cochainComplex Γ(N, U.1) B.generators
  let n := B.generators.length
  (K.sc n).moduleCatOpcyclesIso ≪≫
    (Submodule.Quotient.equiv _ _ (evalTop Γ(N, U.1) B.generators) (by
      rw [topBoundary, listSubmodule, RegularKoszulResolution.generatedIdeal, B.ideal_eq])).toModuleIso

@[reassoc] private lemma algebraicTopQuotient_eval (B : Presentation i U) (N : X.Modules) :
    (cochainComplex Γ(N, U.1) B.generators).pOpcycles B.generators.length ≫
      (algebraicTopQuotient B N).hom = quotientEvaluation B N := by
  change ((cochainComplex Γ(N, U.1) B.generators).sc B.generators.length).pOpcycles ≫
    (algebraicTopQuotient B N).hom = _
  simp only [algebraicTopQuotient, Iso.trans_hom,
    ShortComplex.pOpcycles_comp_moduleCatOpcyclesIso_hom_assoc]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  rfl

private lemma topClass_homologyι {Y : Scheme.{u}} {K : Complex Y} (r : ℤ)
    (h : IsZero (K.X (r+1))) :
    topClass r h ≫ K.homologyι r = K.pOpcycles r := by
  rw [topClass, Category.assoc, K.homology_π_ι, liftCycles_i_assoc, Category.id_comp]

theorem topQuotient : topQuotientType.{u} := by
  intro Z X i U B N hflat
  let M := Γ(N, U.1)
  let x := B.generators
  let A₀ := A U
  let n := x.length
  let K := cochainComplex M x
  let F := tilde.functor A₀
  let L := (F.mapHomologicalComplex (.up ℕ)).obj K
  let e := ComplexShape.embeddingUpNat
  let T := L.extend e
  letI : F.PreservesHomology := tildeExact A₀
  have hz : IsZero (T.X ((n : ℤ) + 1)) := by
    have hn : e.f (n+1) = (n : ℤ) + 1 := by simp [e]
    exact (F.map_isZero (ModuleCat.isZero_iff_subsingleton.mpr
      (cochain_bounded M x _ (by omega)))).of_iso (L.extendXIso e hn)
  have hn : e.f n = (n : ℤ) := rfl
  have hnext : (ComplexShape.up ℤ).next (n : ℤ) = (n : ℤ)+1 :=
    (ComplexShape.up ℤ).next_eq' (ComplexShape.up_mk _ _ rfl)
  let E : T.opcycles (n : ℤ) ≅ tilde (coefficientQuotient B N) :=
    L.extendOpcyclesIso e hn ≪≫ (K.sc n).mapOpcyclesIso F ≪≫ F.mapIso (algebraicTopQuotient B N)
  let τ : T.homology (n : ℤ) ≅ tilde (coefficientQuotient B N) :=
    T.isoHomologyι _ _ hnext (hz.eq_of_tgt _ _) ≪≫ E
  refine ⟨⟨hz, τ, ?_, ?_⟩⟩
  · have heq : ((K.sc n).map F).pOpcycles ≫ ((K.sc n).mapOpcyclesIso F).hom =
        F.map (K.sc n).pOpcycles :=
      ((K.sc n).rightHomologyData.map F).pOpcycles_comp_opcyclesIso_hom
    have htail : L.pOpcycles n ≫ ((K.sc n).mapOpcyclesIso F).hom ≫
        F.map (algebraicTopQuotient B N).hom = F.map (quotientEvaluation B N) :=
      ((reassoc_of% heq) (F.map (algebraicTopQuotient B N).hom)).trans (by
        rw [← Functor.map_comp]
        exact congrArg F.map (algebraicTopQuotient_eval B N))
    calc
      _ = (topClass (K := T) (n : ℤ) hz ≫ T.homologyι (n : ℤ)) ≫ E.hom := by
        change topClass (K := T) (n : ℤ) hz ≫ (T.homologyι (n : ℤ) ≫ E.hom) = _
        exact (Category.assoc _ _ _).symm
      _ = T.pOpcycles (n : ℤ) ≫ E.hom :=
        congrArg (fun f => f ≫ E.hom) (topClass_homologyι (K := T) (n : ℤ) hz)
      _ = (L.extendXIso e hn).hom ≫ (L.pOpcycles n ≫ ((K.sc n).mapOpcyclesIso F).hom ≫
          F.map (algebraicTopQuotient B N).hom) :=
        (reassoc_of% (pOpcycles_extendOpcyclesIso_hom L e hn))
          (((K.sc n).mapOpcyclesIso F).hom ≫ F.map (algebraicTopQuotient B N).hom)
      _ = _ := congrArg ((L.extendXIso e hn).hom ≫ ·) htail
  · intro r hr
    by_cases hp : 0 ≤ r
    · let j := r.toNat
      have hj : e.f j = r := by simp [e, j, Int.toNat_of_nonneg hp]
      have hne : j ≠ n := by intro h; apply hr; rw [← hj, h]; rfl
      have hw : RingTheory.Sequence.IsWeaklyRegular M x := by
        have h : RingTheory.Sequence.IsWeaklyRegular (A₀ ⊗[A₀] M) x :=
          B.regular.toIsWeaklyRegular.isWeaklyRegular_rTensor
        exact ((TensorProduct.lid A₀ M).isWeaklyRegular_congr x).mp h
      have hh := (RegularKoszulResolution.dualCohomology M x hw).1 j hne
      exact ((F.map_isZero hh).of_iso ((K.sc j).mapHomologyIso F)).of_iso
        (L.extendHomologyIso e hj)
    · have ho := isZero_extend_X L e r (fun j hj => by simp [e] at hj; omega)
      exact (ExactAt.of_isZero ho).isZero_homology

end TopQuotient


section AffineHom

private def globalHomOn {Y : Scheme.{u}} {P Q : Y.Modules} (f : P ⟶ Q) : HomOn P Q ⊤ :=
  ⟨Functor.whiskerLeft (Over.forget (⊤ : Y.Opens)).op f.mapPresheaf, fun _ a s => f.app_smul a s⟩

private def ofGlobalHomOn {Y : Scheme.{u}} {P Q : Y.Modules} (v : HomOn P Q ⊤) : P ⟶ Q where
  val := PresheafOfModulesOfCommRing.homMk
    (fun W =>
      let t : Over (⊤ : Y.Opens) := Over.mk (homOfLE (show W.unop ≤ ⊤ from le_top))
      ModuleCat.ofHom (X := P.val.obj W) (Y := Q.val.obj W)
        { toFun := fun m => v.val.apply t m
          map_add' := fun a b => map_add (v.val.app (op t)).hom a b
          map_smul' := v.map_smul t })
    (fun {V W} f => by
      let t : Over (⊤ : Y.Opens) := Over.mk (homOfLE (show V.unop ≤ ⊤ from le_top))
      let s : Over (⊤ : Y.Opens) := Over.mk (homOfLE (show W.unop ≤ ⊤ from le_top))
      let g : s ⟶ t := Over.homMk f.unop
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro m
      exact ConcreteCategory.congr_hom (v.val.naturality g.op) m)

private def globalHomEquiv {Y : Scheme.{u}} (P Q : Y.Modules) : (P ⟶ Q) ≃ HomOn P Q ⊤ where
  toFun := globalHomOn
  invFun := ofGlobalHomOn
  left_inv f := by ext W m; rfl
  right_inv v := by
    apply homOn_ext
    rintro ⟨h⟩ m
    rfl

private def homSectionEquiv {Y : Scheme.{u}} (P Q : Y.Modules) :
    HomOn P Q ⊤ ≃ₗ[Γ(Y, ⊤)] (sectionModule (internalHom P Q) ⊤) := by
  letI := LineBundles.homSections Y P Q
  let F := PresheafOfModules.evaluation Y.ringCatSheaf.obj (op (⊤ : Y.Opens))
  exact (F.mapIso (asIso (homToSheaf P Q))).toLinearEquiv

private def affineHomEquiv {R : CommRingCat.{u}} (P M : ModuleCat R) :
    moduleSpecΓFunctor.obj (internalHom (tilde P) (tilde M)) ≃ (P →ₗ[R] M) :=
  (homSectionEquiv (tilde P) (tilde M)).symm.toEquiv.trans
    ((globalHomEquiv (tilde P) (tilde M)).symm.trans
      ((tilde.fullyFaithfulFunctor (R := R)).homEquiv.symm.trans
        (ModuleCat.homEquiv (R := R) (M := P) (N := M))))

private lemma affineHomEquiv_apply {R : CommRingCat.{u}} (P M : ModuleCat R)
    (s : moduleSpecΓFunctor.obj (internalHom (tilde P) (tilde M))) (p : P) :
    tilde.toOpen M ⊤ (affineHomEquiv P M s p) =
      ((homSectionEquiv (tilde P) (tilde M)).symm s).val.apply
        (Over.mk (𝟙 (⊤ : (Spec R).Opens))) (tilde.toOpen P ⊤ p) := by
  let f := (tilde.fullyFaithfulFunctor (R := R)).homEquiv.symm
    (ofGlobalHomOn ((homSectionEquiv (tilde P) (tilde M)).symm s))
  have hf : tilde.map f = ofGlobalHomOn ((homSectionEquiv (tilde P) (tilde M)).symm s) :=
    (tilde.fullyFaithfulFunctor (R := R)).homEquiv.apply_symm_apply _
  have h := (toOpen_map_apply f ⊤ p).symm
  rw [hf] at h
  exact h

private def affineHomLinearEquiv {R : CommRingCat.{u}} (P M : ModuleCat R) :
    moduleSpecΓFunctor.obj (internalHom (tilde P) (tilde M)) ≃ₗ[R] (P →ₗ[R] M) where
  toEquiv := affineHomEquiv P M
  map_add' s t := by
    apply LinearMap.ext
    intro p
    apply (tilde.isoTop M).toLinearEquiv.injective
    change tilde.toOpen M ⊤ (affineHomEquiv P M (s+t) p) =
      tilde.toOpen M ⊤ (affineHomEquiv P M s p + affineHomEquiv P M t p)
    simp only [map_add, affineHomEquiv_apply]
    rfl
  map_smul' a s := by
    apply LinearMap.ext
    intro p
    apply (tilde.isoTop M).toLinearEquiv.injective
    change tilde.toOpen M ⊤ (affineHomEquiv P M (a • s) p) =
      tilde.toOpen M ⊤ (a • affineHomEquiv P M s p)
    rw [(tilde.toOpen M ⊤).hom.map_smul a]
    simp only [affineHomEquiv_apply]
    let a' : Γ(Spec R, ⊤) := (Scheme.ΓSpecIso R).inv a
    let h := (homSectionEquiv (tilde P) (tilde M)).symm
    let s' : sectionModule (internalHom (tilde P) (tilde M)) ⊤ := s
    let V := Over.mk (𝟙 (⊤ : (Spec R).Opens))
    let m : Γ(tilde P, ⊤) := tilde.toOpen P ⊤ p
    change (h (a' • s')).val.apply V m =
      a' • (show Γ(tilde M, ⊤) from (h s').val.apply V m)
    rw [h.map_smul a' s']
    change (Spec R).presheaf.map (𝟙 (⊤ : (Spec R).Opens)).op a' •
      (show Γ(tilde M, ⊤) from (h s').val.apply V m) =
        a' • (show Γ(tilde M, ⊤) from (h s').val.apply V m)
    simp

private def tildeHomMap {R : CommRingCat.{u}} (P M : ModuleCat R) :
    tilde (ModuleCat.of R (P →ₗ[R] M)) ⟶ internalHom (tilde P) (tilde M) :=
  (tilde.functor R).map (affineHomLinearEquiv P M).toModuleIso.inv ≫
    (internalHom (tilde P) (tilde M)).fromTildeΓ

private lemma tildeHom_formula {R : CommRingCat.{u}} (P M : ModuleCat R) (f : P →ₗ[R] M) :
    (tildeHomMap P M).app ⊤ (tilde.toOpen _ ⊤ f) =
      (homToSheaf _ _).app (op ⊤) (globalHomOn (tilde.map (ModuleCat.ofHom f))) := by
  let e := affineHomLinearEquiv P M
  let g := globalHomOn (tilde.map (ModuleCat.ofHom f))
  change (internalHom (tilde P) (tilde M)).fromTildeΓ.app ⊤
    ((tilde.map e.toModuleIso.inv).app ⊤ (tilde.toOpen _ ⊤ f)) = homSectionEquiv _ _ g
  rw [toOpen_map_apply]
  refine (fromTildeΓ_top _ (e.symm f)).trans ?_
  apply e.injective
  rw [e.apply_symm_apply]
  apply LinearMap.ext
  intro p
  apply (tilde.isoTop M).toLinearEquiv.injective
  change tilde.toOpen M ⊤ (f p) = tilde.toOpen M ⊤ (affineHomEquiv P M
    (homSectionEquiv (tilde P) (tilde M) g) p)
  rw [affineHomEquiv_apply, LinearEquiv.symm_apply_apply]
  exact (toOpen_map_apply (ModuleCat.ofHom f) ⊤ p).symm

private lemma tilde_morphisms_ext {R : CommRingCat.{u}} {P : ModuleCat R}
    {M : (Spec R).Modules} {f g : tilde P ⟶ M}
    (h : ∀ p : P, f.app ⊤ (tilde.toOpen P ⊤ p) = g.app ⊤ (tilde.toOpen P ⊤ p)) : f = g := by
  apply ((tilde.adjunction (R := R)).homEquiv P M).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  apply ModuleCat.hom_ext
  exact LinearMap.ext h

@[reassoc] private lemma tildeHom_precomp {R : CommRingCat.{u}} (H : InternalMaps.{u})
    {P Q : ModuleCat R} (M : ModuleCat R) (b : Q ⟶ P) :
    tildeHomMap P M ≫ H.map (tilde.map b) (𝟙 (tilde M)) =
      tilde.map ((homCoefficient M).map b.op) ≫ tildeHomMap Q M := by
  apply tilde_morphisms_ext
  intro f
  change (H.map (tilde.map b) (𝟙 (tilde M))).app ⊤
      ((tildeHomMap P M).app ⊤ (tilde.toOpen _ ⊤ f)) =
    (tildeHomMap Q M).app ⊤ ((tilde.map ((homCoefficient M).map b.op)).app ⊤
      (tilde.toOpen _ ⊤ f))
  rw [tildeHom_formula, toOpen_map_apply]
  erw [tildeHom_formula Q M (f.comp b.hom)]
  obtain ⟨v, hv, hval⟩ := H.app (tilde.map b) (𝟙 (tilde M)) ⊤
    (globalHomOn (tilde.map (ModuleCat.ofHom f)))
  refine hv.trans ?_
  apply congrArg (fun w : HomOn (tilde Q) (tilde M) ⊤ => (homToSheaf _ _).app (op ⊤) w)
  apply homOn_ext
  intro V z
  rw [hval]
  have hcomp : ModuleCat.ofHom (f.comp b.hom) = b ≫ ModuleCat.ofHom f := rfl
  rw [hcomp, tilde.map_comp]
  rfl

attribute [local instance] Abelian.hasFiniteBiproducts in
private lemma tildeHom_isIso {R : CommRingCat.{u}} (H : InternalMaps.{u}) (P M : ModuleCat R)
    [Module.Free R P] [Module.Finite R P] : IsIso (tildeHomMap P M) := by
  obtain ⟨n, e⟩ := freeTildeIso P
  let Y := Spec R
  let ι := ULift.{u} (Fin n)
  let h₁ := (coefficientCongr (smallMaps H) (e ≪≫ freeBiproduct Y ι)).app (tilde M)
  let h₂ := (biproductComparison (smallMaps H) Y ι).app (tilde M)
  let F := tilde.functor R
  letI : PreservesFiniteLimits F := (DerivedFormalization.AffineModuleSheaves.tilde_exact R).1
  let G := (Functor.const (Discrete ι)).obj M
  let h₃ : tilde (limit G) ≅ limit ((Functor.const (Discrete ι)).obj (tilde M)) :=
    preservesLimitIso F G ≪≫ HasLimit.isoOfNatIso (Functor.constComp _ M F)
  have hqc : (internalHom (tilde P) (tilde M)).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent Y.ringCatSheaf).prop_of_iso (h₃ ≪≫ h₂.symm ≪≫ h₁.symm)
      inferInstance
  letI := hqc
  unfold tildeHomMap
  infer_instance

end AffineHom


section SignedComparison

@[reassoc] private lemma homComposition {Y : Scheme.{u}} (H : InternalMaps.{u})
    {P P' P'' M M' M'' : Y.Modules} (a : P' ⟶ P) (a' : P'' ⟶ P')
    (b : M ⟶ M') (b' : M' ⟶ M'') :
    H.map a b ≫ H.map a' b' = H.map (a' ≫ a) (b ≫ b') :=
  hom_map_comp (smallMaps H) a a' b b'

private lemma homMapZeroRight {Y : Scheme.{u}} (H : InternalMaps.{u})
    {P P' M M' : Y.Modules} (a : P' ⟶ P) :
    H.map a (0 : M ⟶ M') = 0 :=
  hom_map_zero_right (smallMaps H) a

private def homIso {Y : Scheme.{u}} (H : InternalMaps.{u})
    {P P' M M' : Y.Modules} (a : P' ≅ P) (b : M ≅ M') :
    internalHom P M ≅ internalHom P' M' where
  hom := H.map a.hom b.hom
  inv := H.map a.inv b.inv
  hom_inv_id := by
    rw [homComposition H, a.inv_hom_id, b.hom_inv_id]
    exact hom_map_id (smallMaps H) _ _
  inv_hom_id := by
    rw [homComposition H, a.hom_inv_id, b.inv_hom_id]
    exact hom_map_id (smallMaps H) _ _

private lemma homZeroTarget {Y : Scheme.{u}} (H : InternalMaps.{u}) (P : Y.Modules)
    {M : Y.Modules} (h : IsZero M) : IsZero (internalHom P M) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  rw [← hom_map_id (smallMaps H) P M, h.eq_of_src (𝟙 M) 0, hom_map_zero_right (smallMaps H)]

private def singleTargetFactor {Y : Scheme.{u}} {H : InternalMaps.{u}} (S : SignedModel H)
    (K : Complex Y) (M : Y.Modules) (r p : ℤ) (hp : p+r=0) :
    (totalObj S K (singleZero M)).X r ≅ internalHom (K.X p) ((singleZero M).X 0) := by
  classical
  let B := singleZero M
  let t₀ : Triplet r := ⟨p, 0, hp⟩
  have ht (t : Triplet r) (h : t.q = 0) : t₀ = t := by
    obtain ⟨a,b,hab⟩ := t
    change b = 0 at h
    cases h
    obtain rfl : a = p := by omega
    rfl
  let P (t : Triplet r) := internalHom (K.X t.p) (B.X t.q)
  let f (t : Triplet r) : P t₀ ⟶ P t :=
    if h : t.q = 0 then eqToHom (congrArg P (ht t h)) else 0
  have hf : f t₀ = 𝟙 (P t₀) := by simp [f, t₀]
  refine ⟨projection S K B r t₀, Pi.lift f ≫ (S.degreeIso K B r).inv, ?_, ?_⟩
  · apply projection_ext
    intro t
    by_cases h : t.q = 0
    · rw [← ht t h]
      change ((S.degreeIso K B r).hom ≫ Pi.π P t₀ ≫ Pi.lift f ≫
          (S.degreeIso K B r).inv) ≫ (S.degreeIso K B r).hom ≫ Pi.π P t₀ =
        𝟙 _ ≫ (S.degreeIso K B r).hom ≫ Pi.π P t₀
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Pi.lift_comp_π, hf, Category.id_comp,
        Category.comp_id]
    · exact (homZeroTarget H (K.X t.p)
        (isZero_single_obj_X _ _ _ _ h)).eq_of_tgt _ _
  · change (Pi.lift f ≫ (S.degreeIso K B r).inv) ≫
      (S.degreeIso K B r).hom ≫ Pi.π P t₀ = 𝟙 _
    rw [Category.assoc, Iso.inv_hom_id_assoc, Pi.lift_comp_π, hf]

private def singleTargetDegree {Y : Scheme.{u}} {H : InternalMaps.{u}} (S : SignedModel H)
    (K : Complex Y) (M : Y.Modules) (r p : ℤ) (hp : p+r=0) :
    (totalObj S K (singleZero M)).X r ≅ internalHom (K.X p) M :=
  singleTargetFactor S K M r p hp ≪≫
    homIso H (Iso.refl _) (singleObjXSelf (.up ℤ) 0 M)

private lemma signedTarget_d {Y : Scheme.{u}} {H : InternalMaps.{u}} (S : SignedModel H)
    (K : Complex Y) (M : Y.Modules) (r s : ℤ) (h : r+1=s) (p : ℤ) (hp : p+s=0) :
    (totalObj S K (singleZero M)).d r s ≫ (singleTargetDegree S K M s p hp).hom =
      s.negOnePow • ((singleTargetDegree S K M r (p+1) (by omega)).hom ≫
        H.map (K.d p (p+1)) (𝟙 M)) := by
  let B := singleZero M
  let b := singleObjXSelf (.up ℤ) 0 M
  change (totalObj S K B).d r s ≫
    (projection S K B s ⟨p,0,hp⟩ ≫ H.map (𝟙 (K.X p)) b.hom) = _
  rw [← Category.assoc]
  rw [S.differential K B r s h p 0 hp, single_obj_d]
  erw [homMapZeroRight H]
  simp only [comp_zero, zero_add, Linear.units_smul_comp, Category.assoc, homComposition H,
    Category.id_comp]
  change _ = s.negOnePow •
    (projection S K B r ⟨p+1,0,by omega⟩ ≫ H.map (𝟙 (K.X (p+1))) b.hom ≫ _)
  rw [homComposition H]
  simp only [Category.comp_id, projection, Category.assoc]

private def sumDegrees : ℕ → ℤ
  | 0 => 0
  | q+1 => sumDegrees q + (q+1 : ℤ)

/-- The interval sum of the differential signs, normalized at the list length. -/
private def weight (c q : ℕ) : ℤˣ := (sumDegrees q - sumDegrees c).negOnePow

private lemma weight_succ (c q : ℕ) :
    weight c (q+1) = (q+1 : ℤ).negOnePow * weight c q := by
  simp only [weight, sumDegrees]
  rw [show sumDegrees q + (↑q + 1) - sumDegrees c =
    (↑q + 1) + (sumDegrees q - sumDegrees c) by omega, Int.negOnePow_add]

private def weightIso {Y : Scheme.{u}} (J : Y.Modules) (a : ℤˣ) : J ≅ J where
  hom := a • 𝟙 J
  inv := a⁻¹ • 𝟙 J
  hom_inv_id := by simp [Linear.comp_units_smul, smul_smul]
  inv_hom_id := by simp [Linear.comp_units_smul, smul_smul]

variable {H : InternalMaps.{u}}

private abbrev algebraicTerm (B : Presentation i U) (N : X.Modules)
    (r : ℤ) (q : ℕ) (hr : (q : ℤ) = r) :
    (algebraicDual B N).X r ≅ tilde ((cochainComplex Γ(N, U.1) B.generators).X q) :=
  extendXIso _ _ hr

private abbrev sourceTerm (B : Presentation i U) (p : ℤ) (q : ℕ) (hp : -(q : ℤ) = p) :
    (koszul B).X p ≅ tilde ((listComplex B.generators).X q) :=
  extendXIso _ _ hp

private def transportedTerm (S : SignedModel H) (B : Presentation i U) (N : X.Modules)
    (e : tilde (sectionModule N U.1) ≅ (restrict U).obj N) (r p : ℤ) (q : ℕ)
    (hr : (q : ℤ) = r) (hp : -(q : ℤ) = p) :
    (algebraicDual B N).X r ≅ (signedDual S B N).X r := by
  let P := (listComplex B.generators).X q
  let M := sectionModule N U.1
  let h := listComplex_finiteFree B.generators q
  letI : Module.Free (A U) P := h.1
  letI : Module.Finite (A U) P := h.2
  letI : IsIso (tildeHomMap P M) := tildeHom_isIso H P M
  exact weightIso _ (weight B.generators.length q) ≪≫ algebraicTerm B N r q hr ≪≫
    asIso (tildeHomMap P M) ≪≫ homIso H (sourceTerm B p q hp) e ≪≫
      (singleTargetDegree S (koszul B) ((restrict U).obj N) r p (by omega)).symm

private lemma transportedTerm_p (S : SignedModel H) (B : Presentation i U) (N : X.Modules)
    (e : tilde (sectionModule N U.1) ≅ (restrict U).obj N) (r p p' : ℤ) (q : ℕ)
    (hr : (q : ℤ) = r) (hp : -(q : ℤ) = p) (hp' : -(q : ℤ) = p') :
    transportedTerm S B N e r p q hr hp = transportedTerm S B N e r p' q hr hp' := by
  obtain rfl : p' = p := hp'.symm.trans hp
  rfl

private lemma signedZeroNeg (S : SignedModel H) (B : Presentation i U) (N : X.Modules)
    (r : ℤ) (hr : r < 0) : IsZero ((signedDual S B N).X r) := by
  have h : IsZero ((koszul B).X (-r)) :=
    isZero_extend_X _ ComplexShape.embeddingDownNat (-r) (fun q h => by
      simp only [ComplexShape.embeddingDownNat_f] at h
      omega)
  exact (hom_zero_source (smallMaps H) h ((restrict U).obj N)).of_iso
    (singleTargetDegree S (koszul B) ((restrict U).obj N) r (-r) (neg_add_cancel r))

private lemma algebraicZeroNeg (B : Presentation i U) (N : X.Modules)
    (r : ℤ) (hr : r < 0) : IsZero ((algebraicDual B N).X r) :=
  isZero_extend_X _ ComplexShape.embeddingUpNat r (fun q h => by
    simp only [ComplexShape.embeddingUpNat_f] at h
    omega)

private def signedDegree (S : SignedModel H) (B : Presentation i U) (N : X.Modules)
    (e : tilde (sectionModule N U.1) ≅ (restrict U).obj N) (r : ℤ) :
    (algebraicDual B N).X r ≅ (signedDual S B N).X r :=
  if h : 0 ≤ r then transportedTerm S B N e r (-r) r.toNat (Int.toNat_of_nonneg h)
    (by rw [Int.toNat_of_nonneg h])
  else (algebraicZeroNeg B N r (by omega)).iso (signedZeroNeg S B N r (by omega))

private lemma signedDegree_eq (S : SignedModel H) (B : Presentation i U) (N : X.Modules)
    (e : tilde (sectionModule N U.1) ≅ (restrict U).obj N) (r p : ℤ) (q : ℕ)
    (hr : (q : ℤ) = r) (hp : -(q : ℤ) = p) :
    signedDegree S B N e r = transportedTerm S B N e r p q hr hp := by
  subst r
  rw [signedDegree, dite_eq_left (by omega)]
  simp only [Int.toNat_natCast]
  apply transportedTerm_p

private lemma signedDegree_comm (S : SignedModel H) (B : Presentation i U) (N : X.Modules)
    (e : tilde (sectionModule N U.1) ≅ (restrict U).obj N)
    (r s : ℤ) (h : (ComplexShape.up ℤ).Rel r s) :
    (signedDegree S B N e r).hom ≫ (signedDual S B N).d r s =
      (algebraicDual B N).d r s ≫ (signedDegree S B N e s).hom := by
  have hs : r + 1 = s := h
  by_cases hr : 0 ≤ r
  · let q := r.toNat
    have hq : (q : ℤ) = r := Int.toNat_of_nonneg hr
    have hq' : ((q+1 : ℕ) : ℤ) = s := by omega
    let p := -s
    have hp : -((q+1 : ℕ) : ℤ) = p := by rw [hq']
    have hp' : -(q : ℤ) = p+1 := by rw [hq]; dsimp [p]; omega
    let P := listComplex B.generators
    let M := sectionModule N U.1
    let F := tilde.functor (A U)
    let K := koszul B
    let L := algebraicDual B N
    let M' := (restrict U).obj N
    let u := sourceTerm B (p+1) q hp'
    let v := sourceTerm B p (q+1) hp
    let a := algebraicTerm B N r q hq
    let b := algebraicTerm B N s (q+1) hq'
    let d := P.d (q+1) q
    let j := singleTargetDegree S K M' r (p+1) (by omega)
    let k := singleTargetDegree S K M' s p (by dsimp [p]; omega)
    have hu : K.d p (p+1) ≫ u.hom = v.hom ≫ tilde.map d := by
      have hh := extend_d_eq ((F.mapHomologicalComplex (.down ℕ)).obj P)
        ComplexShape.embeddingDownNat hp hp'
      exact (congrArg (fun f => f ≫ u.hom) hh).trans
        (by
          change (v.hom ≫ tilde.map d ≫ u.inv) ≫ u.hom = _
          simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id])
    have ha : L.d r s ≫ b.hom = a.hom ≫ tilde.map ((homCoefficient M).map d.op) := by
      have hh := extend_d_eq
        ((F.mapHomologicalComplex (.up ℕ)).obj (cochainComplex Γ(N, U.1) B.generators))
        ComplexShape.embeddingUpNat hq hq'
      exact (congrArg (fun f => f ≫ b.hom) hh).trans
        (by
          change (a.hom ≫ tilde.map ((homCoefficient M).map d.op) ≫ b.inv) ≫ b.hom = _
          simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id])
    have hweight : weight B.generators.length (q+1) =
        s.negOnePow * weight B.generators.length q := by
      rw [← hq', weight_succ]
      rfl
    rw [signedDegree_eq S B N e r (p+1) q hq hp',
      signedDegree_eq S B N e s p (q+1) hq' hp]
    apply (cancel_mono k.hom).mp
    simp only [transportedTerm, Iso.trans_hom, Iso.symm_hom, asIso_hom, Category.assoc]
    change (weight B.generators.length q • 𝟙 _) ≫ a.hom ≫ tildeHomMap (P.X q) M ≫
      H.map u.hom e.hom ≫ j.inv ≫ ((signedDual S B N).d r s ≫ k.hom) =
        L.d r s ≫ (weight B.generators.length (q+1) • 𝟙 _) ≫ b.hom ≫
          tildeHomMap (P.X (q+1)) M ≫ H.map v.hom e.hom ≫ k.inv ≫ k.hom
    rw [signedTarget_d S K M' r s hs p (by dsimp [p]; omega)]
    simp only [Linear.comp_units_smul, Linear.units_smul_comp, smul_smul]
    rw [hweight]
    apply congrArg ((s.negOnePow * weight B.generators.length q) • ·)
    change 𝟙 _ ≫ a.hom ≫ tildeHomMap (P.X q) M ≫ H.map u.hom e.hom ≫ j.inv ≫
        j.hom ≫ H.map (K.d p (p+1)) (𝟙 M') =
      L.d r s ≫ 𝟙 _ ≫ b.hom ≫ tildeHomMap (P.X (q+1)) M ≫ H.map v.hom e.hom ≫
        k.inv ≫ k.hom
    simp only [Category.id_comp, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← Category.assoc (L.d r s) b.hom, ha, Category.assoc, ← tildeHom_precomp_assoc H M d]
    simp only [homComposition H, hu]
    rw [Category.comp_id, Category.id_comp]
  · exact (algebraicZeroNeg B N r (by omega)).eq_of_src _ _

theorem signedComparison : signedComparisonType.{u} := by
  intro Z X i U B H S N hN
  let c := B.generators.length
  let e := chartTilde U N
  let a := Hom.isoOfComponents (signedDegree S B N e) (signedDegree_comm S B N e)
  refine ⟨⟨a, e, chartTilde_formula U N, ?_⟩⟩
  intro f
  let P := (listComplex B.generators).X c
  let M := sectionModule N U.1
  let g := globalHomOn (tilde.map (ModuleCat.ofHom (R := A U) f) ≫ e.hom)
  refine ⟨g, ?_, fun v => ?_⟩
  · have he := signedDegree_eq S B N e (c : ℤ) (-(c : ℤ)) c rfl rfl
    have ht : (topTerm B N).inv ≫ a.hom.f (c : ℤ) ≫ topProjection S B N =
        tildeHomMap P M ≫ H.map (𝟙 (tilde P)) e.hom := by
      change (topTerm B N).inv ≫ (signedDegree S B N e (c : ℤ)).hom ≫
        topProjection S B N = _
      rw [he]
      let k := singleTargetDegree S (koszul B) ((restrict U).obj N) (c : ℤ)
        (-(c : ℤ)) (neg_add_cancel _)
      have hk : topProjection S B N = k.hom ≫ H.map (topSource B).inv (𝟙 _) := by
        dsimp only [topProjection, k, singleTargetDegree, singleTargetFactor, Iso.trans_hom,
          homIso, Iso.refl_hom, projection]
        simp only [Category.assoc, homComposition H, Category.comp_id]
        rfl
      rw [hk]
      simp only [transportedTerm, Iso.trans_hom, Iso.symm_hom, asIso_hom, Category.assoc,
        weightIso, homIso]
      change (topTerm B N).inv ≫ (weight c c • 𝟙 _) ≫ (topTerm B N).hom ≫
        tildeHomMap P M ≫ H.map (topSource B).hom e.hom ≫ k.inv ≫ k.hom ≫
          H.map (topSource B).inv (𝟙 _) = _
      simp only [weight, sub_self, Int.negOnePow_zero, one_smul,
        Iso.inv_hom_id_assoc, homComposition H, Category.comp_id, Iso.inv_hom_id]
      erw [Category.id_comp, Iso.inv_hom_id_assoc]
    rw [ht]
    change (H.map (𝟙 (tilde P)) e.hom).app ⊤ ((tildeHomMap P M).app ⊤
      (tilde.toOpen _ ⊤ f)) = _
    rw [tildeHom_formula]
    obtain ⟨v, hv, hval⟩ := H.app (𝟙 (tilde P)) e.hom ⊤
      (globalHomOn (tilde.map (ModuleCat.ofHom (R := A U) f)))
    refine hv.trans ?_
    apply congrArg (fun w : HomOn _ _ ⊤ => (homToSheaf _ _).app (op ⊤) w)
    apply homOn_ext
    intro V z
    rw [hval]
    rfl
  · exact congrArg (fun z : Γ(tilde M, ⊤) => e.hom.app ⊤ z)
      (toOpen_map_apply (ModuleCat.ofHom (R := A U) f) ⊤ v)

end SignedComparison

end SchemeFoundations.AffineRegularImmersionKoszulModel

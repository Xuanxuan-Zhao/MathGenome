import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.FlatHigherImageBaseChange
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FlatAffineCochainBaseChange
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FlatPrincipalRestriction
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FlatAffineComparisonNormalization
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.HigherImageBaseChangeMap
import Batteries.Tactic.OpenPrivate

/-! Quasi-coherence and flat base change for higher direct images, obtained
from the affine calculations by restriction to affine open charts. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Specs.SchemeFoundations.DerivedSchemeSections (higherDirectImageValue)
open Specs.SchemeFoundations.HigherImageBaseChangeMap
  (comparisonValueOnSquare openRestrictionType transitivityType unadjointed)

set_option linter.style.haveILetI false

universe u

noncomputable section

namespace SchemeFoundations.FlatHigherImageBaseChange

private theorem quasicoherentOfPullbackIso {X Y : Scheme.{u}} (i : X ⟶ Y)
    [IsIso i] (M : Y.Modules) (hM : ((Scheme.Modules.pullback i).obj M).IsQuasicoherent) :
    M.IsQuasicoherent := by
  let e := asIso i
  letI : ((Scheme.Modules.restrictFunctor i).obj M).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
      ((Scheme.Modules.restrictFunctorIsoPullback i).app M).symm hM
  let c := (Scheme.Modules.restrictFunctorComp e.inv i).symm ≪≫
    Scheme.Modules.restrictFunctorCongr e.inv_hom_id ≪≫ Scheme.Modules.restrictFunctorId
  exact (SheafOfModules.isQuasicoherent Y.ringCatSheaf).prop_of_iso (c.app M)
    (Scheme.Modules.isQuasicoherent_restrictFunctor e.inv _)

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
private theorem quasicoherentOverOfRestrict {X : Scheme.{u}} (M : X.Modules) (U : X.Opens)
    (hM : (M.restrict U.ι).IsQuasicoherent) : (M.over U).IsQuasicoherent := by
  let e := Scheme.Modules.overEquiv U
  let eM := (Scheme.Modules.overFunctorEquiv U).app M
  have h : (e.functor.obj (M.over U)).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent U.toScheme.ringCatSheaf).prop_of_iso eM.symm hM
  letI := h
  have hInv : (e.inverse.obj (e.functor.obj (M.over U))).IsQuasicoherent := by
    let φ := (U.sheafRestrictSheafEquivOver.app X.ringCatSheaf).inv
    haveI : IsIso φ := inferInstanceAs (IsIso (U.sheafRestrictSheafEquivOver.app X.ringCatSheaf).inv)
    let G := U.overEquivalence.functor
    let J := (Opens.grothendieckTopology X).over U
    let K := Opens.grothendieckTopology U
    letI : G.IsDenseSubsite J K := U.instIsDenseSubsiteOverSubtypeMemOverGrothendieckTopologyFunctorOverEquivalence
    letI (V : Over U) : (Over.post G).IsContinuous (J.over V) (K.over (G.obj V)) := by
      apply (Functor.isContinuous_iff_coverPreserving (F := Over.post (X := V) G) (J := J.over V) (K := K.over (G.obj V))).2
      exact CoverPreserving.overPost V (CoverPreserving.of_isContinuous G J K)
    exact SheafOfModules.isQuasicoherent_pushforward_of_isLeftAdjoint (J := K) (K := J) G φ
      (U.sheafOfModulesEquivOverInverseUnit X.ringCatSheaf)
  exact (SheafOfModules.isQuasicoherent (X.ringCatSheaf.over U)).prop_of_iso
    (e.unitIso.app (M.over U)).symm hInv

/-- Quasi-coherence can be checked after pullback to spectra of the affine opens. -/
private theorem quasicoherentOfAffinePullbacks {X : Scheme.{u}} (M : X.Modules)
    (hM : ∀ U : X.affineOpens, ((Scheme.Modules.pullback U.2.fromSpec).obj M).IsQuasicoherent) :
    M.IsQuasicoherent := by
  letI (U : X.affineOpens) : (M.over U.1).IsQuasicoherent := by
    apply quasicoherentOverOfRestrict
    let e := (Scheme.Modules.restrictFunctorIsoPullback U.1.ι).app M
    refine (SheafOfModules.isQuasicoherent U.1.toScheme.ringCatSheaf).prop_of_iso e.symm ?_
    apply quasicoherentOfPullbackIso U.2.isoSpec.inv
    exact (SheafOfModules.isQuasicoherent (Spec Γ(X, U.1)).ringCatSheaf).prop_of_iso
      ((Scheme.Modules.pullbackComp U.2.isoSpec.inv U.1.ι).app M).symm (hM U)
  exact SheafOfModules.IsQuasicoherent.of_coversTop M (fun U : X.affineOpens => U.1)
    ((_root_.Opens.coversTop_iff X _).mpr (iSup_affineOpens_eq_top X))

/-- Quasi-coherence of higher images over arbitrary bases follows from the
calculation over spectra by the canonical comparison for open immersions. -/
private theorem higherImageQuasicoherentOfSpectra
    (openRestriction : openRestrictionType.{u})
    (affineCase : ∀ {A : CommRingCat.{u}} {X : Scheme.{u}} (f : X ⟶ Spec A)
      [QuasiCompact f] [QuasiSeparated f] (M : X.Modules), M.IsQuasicoherent → ∀ q : ℕ,
      ((higherDirectImageValue f q).obj M).IsQuasicoherent) :
    Specs.SchemeFoundations.FlatHigherImageBaseChange.quasiCoherentType.{u} := by
  intro X S f hfc hfs M hM q
  apply quasicoherentOfAffinePullbacks
  intro U
  let g : Spec Γ(S, U.1) ⟶ S := U.2.fromSpec
  let a := pullback.fst f g
  let b := pullback.snd f g
  have hs : IsPullback a b f g := IsPullback.of_hasPullback f g
  letI : IsOpenImmersion g := U.2.isOpenImmersion_fromSpec
  letI : IsOpenImmersion a := MorphismProperty.pullback_fst f g (P := @IsOpenImmersion) inferInstance
  letI : QuasiSeparated b := inferInstanceAs (QuasiSeparated (pullback.snd f g))
  letI : QuasiCompact b := inferInstanceAs (QuasiCompact (pullback.snd f g))
  letI := hM
  have hN : ((Scheme.Modules.pullback a).obj M).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent (pullback f g).ringCatSheaf).prop_of_iso
      ((Scheme.Modules.restrictFunctorIsoPullback a).app M) inferInstance
  letI := openRestriction hs q M
  exact (SheafOfModules.isQuasicoherent (Spec Γ(S, U.1)).ringCatSheaf).prop_of_iso
    (asIso (comparisonValueOnSquare hs q M)).symm (affineCase b _ hN q)

section Pasting

open CategoryTheory.Category

private theorem adjointComposite {S T W : Scheme.{u}} (g : T ⟶ S) (j : W ⟶ T)
    {M : S.Modules} {N : W.Modules}
    (v : (Scheme.Modules.pullback j).obj ((Scheme.Modules.pullback g).obj M) ⟶ N) :
    (Scheme.Modules.pullbackPushforwardAdjunction (j ≫ g)).homEquiv M N
        ((Scheme.Modules.pullbackComp j g).inv.app M ≫ v) =
      (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv M _
        ((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ N v) ≫
        (Scheme.Modules.pushforwardComp j g).hom.app N := by
  let adj := (Scheme.Modules.pullbackPushforwardAdjunction g).comp
    (Scheme.Modules.pullbackPushforwardAdjunction j)
  let adj' := Scheme.Modules.pullbackPushforwardAdjunction (j ≫ g)
  let α := (Scheme.Modules.pullbackComp j g).inv
  let β := (Scheme.Modules.pushforwardComp j g).hom
  change adj'.homEquiv M N (α.app M ≫ v) = adj.homEquiv M N v ≫ β.app N
  have h := unit_conjugateEquiv adj adj' α M
  rw [Scheme.Modules.conjugateEquiv_pullbackComp_inv] at h
  simp only [Adjunction.homEquiv_unit, Functor.map_comp, assoc]
  change adj.unit.app M ≫ β.app _ = adj'.unit.app M ≫ _ at h
  rw [β.naturality v, ← assoc, ← h, assoc]
  rfl

/-- The transitivity of the unadjointed maps, expressed on their pullback
adjoints with the actual pullback composition isomorphisms. -/
private theorem comparisonPaste (transitivity : transitivityType.{u})
    {X X' S T X₂ T₂ : Scheme.{u}} {a : X' ⟶ X} {f : X ⟶ S} {b : X' ⟶ T} {g : T ⟶ S}
    {a₂ : X₂ ⟶ X'} {b₂ : X₂ ⟶ T₂} {g₂ : T₂ ⟶ T}
    (h : IsPullback a b f g) (h₂ : IsPullback a₂ b₂ b g₂) (q : ℕ) (M : X.Modules) :
    comparisonValueOnSquare (h₂.paste_horiz h) q M =
      (Scheme.Modules.pullbackComp g₂ g).inv.app _ ≫
        (Scheme.Modules.pullback g₂).map (comparisonValueOnSquare h q M) ≫
        comparisonValueOnSquare h₂ q ((Scheme.Modules.pullback a).obj M) ≫
        (higherDirectImageValue b₂ q).map ((Scheme.Modules.pullbackComp a₂ a).hom.app M) := by
  let d₁ := Scheme.Modules.pullbackPushforwardAdjunction g
  let d₂ := Scheme.Modules.pullbackPushforwardAdjunction g₂
  let d := Scheme.Modules.pullbackPushforwardAdjunction (g₂ ≫ g)
  let N := (Scheme.Modules.pullback a).obj M
  let x := comparisonValueOnSquare h q M
  let y := comparisonValueOnSquare h₂ q N
  let z := (higherDirectImageValue b₂ q).map ((Scheme.Modules.pullbackComp a₂ a).hom.app M)
  let P := Scheme.Modules.pushforward g
  let Q := Scheme.Modules.pushforward g₂
  let C := (Scheme.Modules.pushforwardComp g₂ g).hom
  apply (d.homEquiv _ _).injective
  change d.homEquiv _ _ ((d.homEquiv _ _).symm _) =
    d.homEquiv _ _ ((Scheme.Modules.pullbackComp g₂ g).inv.app _ ≫
      (Scheme.Modules.pullback g₂).map x ≫ y ≫ z)
  rw [Equiv.apply_symm_apply, adjointComposite]
  change unadjointed _ q M =
    d₁.homEquiv _ _ (d₂.homEquiv _ _ ((Scheme.Modules.pullback g₂).map x ≫ y ≫ z)) ≫ C.app _
  rw [Adjunction.homEquiv_naturality_left d₂ x, Adjunction.homEquiv_naturality_right d₁ x,
    Adjunction.homEquiv_naturality_right d₂ y, Functor.map_comp, assoc]
  have hn := C.naturality z
  change P.map (Q.map z) ≫ C.app _ = C.app _ ≫ _ at hn
  rw [assoc, hn]
  have hx : d₁.homEquiv _ _ x = unadjointed h.w q M := Equiv.apply_symm_apply _ _
  have hy : d₂.homEquiv _ _ y = unadjointed h₂.w q N := Equiv.apply_symm_apply _ _
  rw [hx, hy]
  exact (transitivity h h₂ q M).symm

/-- An isomorphism of modules can be detected after pulling back to open
subschemes covering the target. -/
private theorem isIsoOfOpenPullbacks {T : Scheme.{u}} {M N : T.Modules} (v : M ⟶ N)
    (localIso : ∀ x : T, ∃ (W : Scheme.{u}) (i : W ⟶ T), IsOpenImmersion i ∧
      x ∈ Set.range i ∧ IsIso ((Scheme.Modules.pullback i).map v)) : IsIso v := by
  let E := SheafOfModules.toSheaf.{u} T.ringCatSheaf
  have hs : IsIso (E.map v) := by
    apply (TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso (E.map v)).2
    intro x
    obtain ⟨W, i, hi, ⟨w, rfl⟩, hv⟩ := localIso x
    let e := Scheme.Modules.restrictFunctorIsoPullback i
    let F := Scheme.Modules.restrictFunctor i
    have hF : IsIso (F.map v) := by
      letI := hv
      rw [← isIso_comp_right_iff (F.map v) (e.hom.app N), e.hom.naturality]
      infer_instance
    let K := TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (X := W.toTopCat) w
    let K' := TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (X := T.toTopCat) (i w)
    let d := Scheme.Modules.restrictStalkNatIso i w
    letI : IsIso ((F ⋙ Scheme.Modules.toPresheaf W ⋙ K).map v) :=
      inferInstanceAs (IsIso ((Scheme.Modules.toPresheaf W ⋙ K).map (F.map v)))
    change IsIso ((Scheme.Modules.toPresheaf T ⋙ K').map v)
    rw [← isIso_comp_left_iff (d.hom.app M), ← d.hom.naturality]
    infer_instance
  letI : IsIso ((Scheme.Modules.toPresheaf T).map v) :=
    @Functor.map_isIso _ _ _ _ _ _ (TopCat.Sheaf.forget AddCommGrpCat.{u} T.toTopCat) (E.map v) hs
  exact isIso_of_reflects_iso v (Scheme.Modules.toPresheaf T)

private theorem quasicoherentOfOpenPullback {W T : Scheme.{u}} (i : W ⟶ T)
    [IsOpenImmersion i] (M : T.Modules) (hM : M.IsQuasicoherent) :
    ((Scheme.Modules.pullback i).obj M).IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent W.ringCatSheaf).prop_of_iso
    ((Scheme.Modules.restrictFunctorIsoPullback i).app M) inferInstance

private theorem comparisonCongrSource
    {X X' S T : Scheme.{u}} {a a' : X' ⟶ X} {f : X ⟶ S} {b : X' ⟶ T} {g : T ⟶ S}
    (e : a = a') (h : IsPullback a b f g) (h' : IsPullback a' b f g)
    (q : ℕ) (M : X.Modules) :
    comparisonValueOnSquare h' q M =
      comparisonValueOnSquare h q M ≫
        (higherDirectImageValue b q).map ((Scheme.Modules.pullbackCongr e).hom.app M) := by
  subst a'
  simp [Scheme.Modules.pullbackCongr]

private theorem isIsoComparisonCongrBase
    {X X' S T : Scheme.{u}} {a : X' ⟶ X} {f : X ⟶ S} {b : X' ⟶ T} {g g' : T ⟶ S}
    (e : g = g') (h : IsPullback a b f g) (h' : IsPullback a b f g')
    (q : ℕ) (M : X.Modules) (hi : IsIso (comparisonValueOnSquare h q M)) :
    IsIso (comparisonValueOnSquare h' q M) := by
  subst g'
  exact hi

/-- Glue the comparison over affine open charts of both base schemes. -/
private theorem flatBaseChangeOfSpectra
    (transitivity : transitivityType.{u}) (openRestriction : openRestrictionType.{u})
    (affineCase : ∀ {A B : CommRingCat.{u}} {X X' : Scheme.{u}}
      {a : X' ⟶ X} {f : X ⟶ Spec A} {b : X' ⟶ Spec B} {g : Spec B ⟶ Spec A},
      (h : IsPullback a b f g) → ∀ [QuasiCompact f] [QuasiSeparated f] [Flat g]
      (M : X.Modules), M.IsQuasicoherent → ∀ q : ℕ, IsIso (comparisonValueOnSquare h q M)) :
    Specs.SchemeFoundations.FlatHigherImageBaseChange.flatBaseChangeType.{u} := by
  intro X X' S T a f b g h hqc hqs hg M hM q
  apply isIsoOfOpenPullbacks
  intro x
  have htop : g x ∈ (⨆ U : S.affineOpens, (U : S.Opens)) := by
    rw [iSup_affineOpens_eq_top]
    exact Opens.mem_top (g x)
  obtain ⟨U, hxU⟩ := Opens.mem_iSup.mp htop
  obtain ⟨V, hV, hxV, hVU⟩ := Opens.isBasis_iff_nbhd.mp T.isBasis_affineOpens
    (show x ∈ g ⁻¹ᵁ U.1 from hxU)
  change T.Opens at V
  let hV' : IsAffineOpen V := hV
  let j := U.2.fromSpec
  let i := hV'.fromSpec
  let k := hV'.isoSpec.inv ≫ g.resLE U.1 V hVU ≫ U.2.isoSpec.hom
  have hkj : k ≫ j = i ≫ g := by
    change (hV'.isoSpec.inv ≫ g.resLE U.1 V hVU ≫ U.2.isoSpec.hom) ≫
      U.2.fromSpec = hV'.fromSpec ≫ g
    rw [assoc, assoc, U.2.isoSpec_hom_fromSpec, g.resLE_comp_ι hVU, ← assoc, hV'.isoSpec_inv_ι]
  let α := pullback.fst f j
  let d := pullback.snd f j
  let ha : IsPullback α d f j := IsPullback.of_hasPullback f j
  let β := pullback.fst b i
  let c := pullback.snd b i
  let hb : IsPullback β c b i := IsPullback.of_hasPullback b i
  have houter : IsPullback (β ≫ a) c f (k ≫ j) := hkj.symm ▸ hb.paste_horiz h
  let z := ha.lift (β ≫ a) (c ≫ k) (houter.w.trans (Category.assoc c k j).symm)
  have hz : z ≫ α = β ≫ a := ha.lift_fst _ _ _
  have hzc : z ≫ d = c ≫ k := ha.lift_snd _ _ _
  let hc : IsPullback z c d k := (hz ▸ houter).of_right hzc ha
  letI : Flat k := inferInstanceAs (Flat
    (hV'.isoSpec.inv ≫ g.resLE U.1 V hVU ≫ U.2.isoSpec.hom))
  letI : IsOpenImmersion j := U.2.isOpenImmersion_fromSpec
  letI : IsOpenImmersion i := hV'.isOpenImmersion_fromSpec
  letI : IsOpenImmersion α := MorphismProperty.pullback_fst f j (P := @IsOpenImmersion) inferInstance
  letI : QuasiCompact d := inferInstanceAs (QuasiCompact (pullback.snd f j))
  letI : QuasiSeparated d := inferInstanceAs (QuasiSeparated (pullback.snd f j))
  let N := (Scheme.Modules.pullback a).obj M
  have hca := affineCase hc ((Scheme.Modules.pullback α).obj M)
    (quasicoherentOfOpenPullback α M hM) q
  have hha := openRestriction ha q M
  have hhb := openRestriction hb q N
  have h₁ : IsIso (comparisonValueOnSquare houter q M) := by
    rw [comparisonCongrSource hz (hc.paste_horiz ha), comparisonPaste transitivity ha hc]
    infer_instance
  have h₂ := isIsoComparisonCongrBase hkj houter (hb.paste_horiz h) q M h₁
  have hx : x ∈ Set.range i := by
    rw [show Set.range i = (V : Set T) from hV'.range_fromSpec]
    exact hxV
  refine ⟨_, i, inferInstance, hx, ?_⟩
  rw [comparisonPaste transitivity h hb, isIso_comp_left_iff] at h₂
  letI := h₂
  exact IsIso.of_isIso_comp_right _
    (comparisonValueOnSquare hb q N ≫
      (higherDirectImageValue c q).map ((Scheme.Modules.pullbackComp β a).hom.app M))

end Pasting

private theorem affineHigherImageAndSectionClass
    {A : CommRingCat.{u}} {X : Scheme.{u}} (p : X ⟶ Spec A)
    [QuasiCompact p] [QuasiSeparated p] (F : X.Modules) (hF : F.IsQuasicoherent) (q : ℕ) :
    ((higherDirectImageValue p q).obj F).IsQuasicoherent ∧
      ∀ I : Specs.SchemeFoundations.HigherImageBaseChangeMap.Model F,
        IsIso (Specs.SchemeFoundations.HigherImageBaseChangeMap.sectionClassMap ⊤
          (((Scheme.Modules.pushforward p).mapHomologicalComplex (.up ℤ)).obj I.complex.obj) q) := by
  apply FlatPrincipalRestriction.higherImageAndSectionClassOfAwayBaseChange p F hF _ q
  intro s
  letI : QuasiCompact (Over.mk p).hom := inferInstanceAs (QuasiCompact p)
  letI : QuasiSeparated (Over.mk p).hom := inferInstanceAs (QuasiSeparated p)
  exact FlatAffineCochainBaseChange.flatBaseChange (algebraMap A (Localization.Away s))
    (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat _ (Submonoid.powers s))) (Over.mk p) F hF

/-- Higher direct images of quasi-coherent modules along qcqs morphisms
are quasi-coherent. -/
theorem quasiCoherent : Specs.SchemeFoundations.FlatHigherImageBaseChange.quasiCoherentType.{u} := by
  apply higherImageQuasicoherentOfSpectra HigherImageBaseChangeMap.openRestriction
  intro A X p _ _ F hF q
  exact (affineHigherImageAndSectionClass p F hF q).1

open LinearAlgebraicGroups.Specs.OrderedCechComparison (SchemeOverRing)
open LinearAlgebraicGroups.Specs.ArithmeticCohomologyBaseChange
  (changeBase fibreProjection fibreSheaf)
open Specs.SchemeFoundations.FlatAffineComparisonNormalization (affineSquare)
open Specs.SchemeFoundations.FlatAffineCochainBaseChange (modelOfInjectiveResolution)
open private isQuasicoherent_pullback_of_affine
  from MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Cohomology.ArithmeticCohomologyBaseChange

set_option backward.isDefEq.respectTransparency false in
private theorem affineComparison {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) (hφ : φ.Flat) (X : SchemeOverRing A)
    [QuasiCompact X.hom] [QuasiSeparated X.hom]
    (F : X.left.Modules) (hF : F.IsQuasicoherent) (q : ℕ) :
    IsIso (comparisonValueOnSquare (affineSquare φ X) q F) := by
  let Y := (changeBase φ).obj X
  let a := fibreProjection φ X
  let G := fibreSheaf φ X F
  letI : IsAffineHom (Spec.map (CommRingCat.ofHom φ)) := inferInstance
  letI : IsAffineHom a := MorphismProperty.of_isPullback (affineSquare φ X).flip inferInstance
  letI : F.IsQuasicoherent := hF
  have hG : G.IsQuasicoherent := isQuasicoherent_pullback_of_affine a F
  letI : QuasiCompact Y.hom := MorphismProperty.of_isPullback (affineSquare φ X) inferInstance
  letI : QuasiSeparated Y.hom := MorphismProperty.of_isPullback (affineSquare φ X) inferInstance
  obtain ⟨hM, hI⟩ := affineHigherImageAndSectionClass X.hom F hF q
  obtain ⟨hN, hJ⟩ := affineHigherImageAndSectionClass Y.hom G hG q
  let I := injectiveResolution F
  let J := injectiveResolution G
  exact FlatAffineComparisonNormalization.comparisonIsIso φ hφ X F hF
    (FlatAffineCochainBaseChange.flatBaseChange φ hφ X F hF)
    q I J hM hN (hI (modelOfInjectiveResolution I)) (hJ (modelOfInjectiveResolution J))

/-- Transport the comparison along the unique isomorphism over both legs
between two pullbacks of the same pair of maps. -/
private theorem comparisonIsoOfChoice
    {X X' Y S T : Scheme.{u}} {a : X' ⟶ X} {f : X ⟶ S} {b : X' ⟶ T} {g : T ⟶ S}
    {a₀ : Y ⟶ X} {b₀ : Y ⟶ T}
    (h : IsPullback a b f g) (h₀ : IsPullback a₀ b₀ f g) (q : ℕ) (M : X.Modules)
    (hIso : IsIso (comparisonValueOnSquare h₀ q M)) :
    IsIso (comparisonValueOnSquare h q M) := by
  let e := h.isoIsPullback X T h₀
  have ha : e.hom ≫ a₀ = a := h.isoIsPullback_hom_fst X T h₀
  have hb : e.hom ≫ b₀ = b := h.isoIsPullback_hom_snd X T h₀
  let h₂ : IsPullback e.hom b b₀ (𝟙 T) := IsPullback.of_horiz_isIso ⟨by simpa using hb⟩
  letI := hIso
  letI := HigherImageBaseChangeMap.openRestriction h₂ q ((Scheme.Modules.pullback a₀).obj M)
  have hp : IsIso (comparisonValueOnSquare (h₂.paste_horiz h₀) q M) := by
    rw [comparisonPaste HigherImageBaseChangeMap.transitivity h₀ h₂]
    infer_instance
  let h' : IsPullback a b f (𝟙 T ≫ g) := ha ▸ h₂.paste_horiz h₀
  have hp' : IsIso (comparisonValueOnSquare h' q M) := by
    rw [comparisonCongrSource ha (h₂.paste_horiz h₀) h']
    infer_instance
  exact isIsoComparisonCongrBase (Category.id_comp g) h' h q M hp'

private theorem flatBaseChangeOnSpectra
    {A B : CommRingCat.{u}} {X X' : Scheme.{u}}
    {a : X' ⟶ X} {f : X ⟶ Spec A} {b : X' ⟶ Spec B} {g : Spec B ⟶ Spec A}
    (h : IsPullback a b f g) [QuasiCompact f] [QuasiSeparated f] [Flat g]
    (F : X.Modules) (hF : F.IsQuasicoherent) (q : ℕ) :
    IsIso (comparisonValueOnSquare h q F) := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective g
  letI : QuasiCompact (Over.mk f).hom := ‹QuasiCompact f›
  letI : QuasiSeparated (Over.mk f).hom := ‹QuasiSeparated f›
  exact comparisonIsoOfChoice h (IsPullback.of_hasPullback f _)
    q F (affineComparison φ.hom (Flat.SpecMap_iff.mp inferInstance) (Over.mk f) F hF q)

/-- The canonical comparison is an isomorphism after any flat base change. -/
theorem flatBaseChange : Specs.SchemeFoundations.FlatHigherImageBaseChange.flatBaseChangeType.{u} :=
  flatBaseChangeOfSpectra HigherImageBaseChangeMap.transitivity
    HigherImageBaseChangeMap.openRestriction flatBaseChangeOnSpectra

end SchemeFoundations.FlatHigherImageBaseChange

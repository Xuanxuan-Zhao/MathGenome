import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.QuasiCoherentDifferentials
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.QuasiCoherentAffineTest
import Mathlib.Algebra.Category.ModuleCat.Stalk
import Mathlib.Topology.Sheaves.Sheafify
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.QuasiCoherentAffineTest
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Specs.SchemeFoundations.RelativeDifferentialSheaf
open Specs.SchemeFoundations.QuasiCoherentDifferentials (AffineSectionsComparison appLE_square)
open PresheafOfModulesOfCommRing (Derivation' Derivation)
open PresheafOfModulesOfCommRing.DifferentialsConstruction

namespace SchemeFoundations.QuasiCoherentDifferentials

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false in
theorem affine_restriction_compatibility_conditional :
    Specs.SchemeFoundations.QuasiCoherentDifferentials.affine_restriction_compatibility := by
  intro X S f U U' V V' i j h h' e e' he he' m
  let g := X.presheaf.map (homOfLE i).op
  have eq : CommRingCat.KaehlerDifferential.map (appLE_square f i j h h') ≫
      (ModuleCat.restrictScalars g.hom).map e'.hom =
      e.hom ≫ (relativeDifferentials f).val.map (homOfLE i).op := by
    apply CommRingCat.KaehlerDifferential.ext
    intro b
    change e'.hom (CommRingCat.KaehlerDifferential.map (appLE_square f i j h h')
      (CommRingCat.KaehlerDifferential.d b)) =
      (relativeDifferentials f).val.map (homOfLE i).op (e.hom (CommRingCat.KaehlerDifferential.d b))
    rw [CommRingCat.KaehlerDifferential.map_d, he, he']
    exact (relativeDifferential f).d_map (homOfLE i).op b
  exact congrArg (fun k => k m) eq

private lemma derivation_kills_localized_base {A A' B : CommRingCat.{u}}
    (g : A ⟶ A') (f : A' ⟶ B) (P : Submonoid A)
    (hP : letI := g.hom.toAlgebra; IsLocalization P A')
    {N : ModuleCat.{u} B} (D : N.Derivation (g ≫ f)) (a : A') :
    D.d (f a) = 0 := by
  letI := g.hom.toAlgebra
  let := hP
  obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective P a
  have hmul : f (IsLocalization.mk' A' r s) * f (g s) = f (g r) := by
    simpa only [map_mul, RingHom.algebraMap_toAlgebra] using congrArg f (IsLocalization.mk'_spec A' r s)
  have hs : IsUnit (f (g s)) := (IsLocalization.map_units A' s).map f.hom
  have hd := D.d_mul (f (IsLocalization.mk' A' r s)) (f (g s))
  have hs₀ : D.d (f (g s)) = 0 := D.d_map s
  have hr₀ : D.d (f (g r)) = 0 := D.d_map r
  rw [hmul, hr₀, hs₀, smul_zero, zero_add] at hd
  exact hs.smul_left_cancel.mp (hd.symm.trans (smul_zero _).symm)

set_option backward.isDefEq.respectTransparency false in
private def localizedBaseLift {A A' B : CommRingCat.{u}} (g : A ⟶ A') (f : A' ⟶ B)
    (P : Submonoid A) (hP : letI := g.hom.toAlgebra; IsLocalization P A') :
    (CommRingCat.KaehlerDifferential (g ≫ f)).Derivation f :=
  let D := CommRingCat.KaehlerDifferential.D (g ≫ f)
  ModuleCat.Derivation.mk D.d D.d_add D.d_mul
    (derivation_kills_localized_base g f P hP D)

set_option backward.isDefEq.respectTransparency false in
private def smallerBaseDerivation {A A' B : CommRingCat.{u}} (g : A ⟶ A') (f : A' ⟶ B) :
    (CommRingCat.KaehlerDifferential f).Derivation (g ≫ f) :=
  let D := CommRingCat.KaehlerDifferential.D f
  ModuleCat.Derivation.mk D.d D.d_add D.d_mul (fun a => D.d_map (g a))

set_option backward.isDefEq.respectTransparency false in
private def localizedBaseIso {A A' B : CommRingCat.{u}} (g : A ⟶ A') (f : A' ⟶ B)
    (P : Submonoid A) (hP : letI := g.hom.toAlgebra; IsLocalization P A') :
    CommRingCat.KaehlerDifferential (g ≫ f) ≅ CommRingCat.KaehlerDifferential f where
  hom := (smallerBaseDerivation g f).desc
  inv := (localizedBaseLift g f P hP).desc
  hom_inv_id := by
    apply CommRingCat.KaehlerDifferential.ext
    intro b
    rw [ModuleCat.comp_apply, ModuleCat.Derivation.desc_d]
    change (localizedBaseLift g f P hP).desc (CommRingCat.KaehlerDifferential.d b) = _
    rw [ModuleCat.Derivation.desc_d]
    rfl
  inv_hom_id := by
    apply CommRingCat.KaehlerDifferential.ext
    intro b
    rw [ModuleCat.comp_apply, ModuleCat.Derivation.desc_d]
    change (smallerBaseDerivation g f).desc (CommRingCat.KaehlerDifferential.d b) = _
    rw [ModuleCat.Derivation.desc_d]
    rfl

set_option backward.isDefEq.respectTransparency false in
private lemma localizedBaseIso_hom_d {A A' B : CommRingCat.{u}} (g : A ⟶ A') (f : A' ⟶ B)
    (P : Submonoid A) (hP : letI := g.hom.toAlgebra; IsLocalization P A') (b : B) :
    (localizedBaseIso g f P hP).hom (CommRingCat.KaehlerDifferential.d b) =
      CommRingCat.KaehlerDifferential.d b :=
  ModuleCat.Derivation.desc_d _ _

set_option backward.isDefEq.respectTransparency false in
private lemma localizedBaseIso_inv_d {A A' B : CommRingCat.{u}} (g : A ⟶ A') (f : A' ⟶ B)
    (P : Submonoid A) (hP : letI := g.hom.toAlgebra; IsLocalization P A') (b : B) :
    (localizedBaseIso g f P hP).inv (CommRingCat.KaehlerDifferential.d b) =
      CommRingCat.KaehlerDifferential.d b :=
  ModuleCat.Derivation.desc_d (localizedBaseLift g f P hP) b

set_option backward.isDefEq.respectTransparency false in
theorem localization_differentials_conditional : Specs.SchemeFoundations.QuasiCoherentDifferentials.localization_differentials := by
  intro A B A' B' f f' g g' h P T
  letI := g.hom.toAlgebra
  letI := g'.hom.toAlgebra
  intro hP hT
  letI := hT
  let k := CommRingCat.KaehlerDifferential.map
    (f := f) (f' := g ≫ f') (g := 𝟙 A) (g' := g') (by simpa using h)
  let e := localizedBaseIso g f' P hP
  have hk : IsLocalizedModule T k.hom := by
    letI := f.hom.toAlgebra
    letI := (g ≫ f').hom.toAlgebra
    haveI : IsScalarTower A B B' := IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom h)
    change IsLocalizedModule T (KaehlerDifferential.map A A B B')
    exact KaehlerDifferential.isLocalizedModule_map A B B' T
  let e' := (ModuleCat.restrictScalars g'.hom).mapIso e
  have he : k ≫ e'.hom = CommRingCat.KaehlerDifferential.map h := by
    apply CommRingCat.KaehlerDifferential.ext
    intro b
    simp only [k, e', Functor.mapIso_hom, ModuleCat.comp_apply,
      ModuleCat.restrictScalars.map_apply, CommRingCat.KaehlerDifferential.map_d]
    exact localizedBaseIso_hom_d g f' P hP _
  rw [← he]
  exact IsLocalizedModule.of_linearEquiv T k.hom e'.toLinearEquiv


open CategoryTheory.Limits
open TopCat.Presheaf (stalkFunctor)

private abbrev ringToAb : CommRingCat.{u} ⥤ Ab.{u} :=
  forget₂ CommRingCat RingCat ⋙ forget₂ RingCat Ab

section Stalks

variable {Y : TopCat.{u}} {R A : Y.Presheaf CommRingCat.{u}}
  (φ : A ⟶ R) (x : Y)

private lemma common_germs (P : Y.Presheaf Ab.{u}) (a : R.stalk x) (m : P.stalk x) :
    ∃ (U : Opens Y) (h : x ∈ U) (r : R.obj (op U)) (s : P.obj (op U)),
      R.germ U x h r = a ∧ P.germ U x h s = m := by
  obtain ⟨U, hU, r, rfl⟩ := R.exists_germ_eq a
  obtain ⟨V, hVU, hV, m, rfl⟩ := P.exists_le_germ_eq m hU
  exact ⟨V, hV, R.map (homOfLE hVU).op r, m, R.germ_res_apply _ _ _ _, rfl⟩

private abbrev modulePresheaf (M : PresheafOfModulesOfCommRing.{u} R) :
    Y.Presheaf Ab.{u} := M.presheaf

variable {M : PresheafOfModulesOfCommRing.{u} R}

set_option backward.isDefEq.respectTransparency false in
private def derivationAdditiveMap (D : M.Derivation' φ) :
    ringToAb.obj (R.stalk x) ⟶ (modulePresheaf M).stalk x :=
  (isColimitOfPreserves ringToAb
    (colimit.isColimit ((OpenNhds.inclusion x).op ⋙ R))).desc
    { pt := (modulePresheaf M).stalk x
      ι :=
        { app U := AddCommGrpCat.ofHom (D.d (X := op U.unop.1)) ≫
            (modulePresheaf M).germ U.unop.1 x U.unop.2
          naturality U V i := by
            ext b
            change (modulePresheaf M).germ V.unop.1 x V.unop.2 (D.d (R.map
              ((OpenNhds.inclusion x).op.map i) b)) =
                (modulePresheaf M).germ U.unop.1 x U.unop.2 (D.d b)
            refine (congrArg ((modulePresheaf M).germ V.unop.1 x V.unop.2)
              (D.d_map ((OpenNhds.inclusion x).op.map i) b)).trans ?_
            exact (modulePresheaf M).germ_res_apply' _ x V.unop.2 _ } }

set_option backward.isDefEq.respectTransparency false in
private lemma derivationAdditiveMap_germ (D : M.Derivation' φ)
    (U : Opens Y) (h : x ∈ U) (b : R.obj (op U)) :
    derivationAdditiveMap φ x D (R.germ U x h b) = (modulePresheaf M).germ U x h (D.d b) := by
  exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
    ((isColimitOfPreserves ringToAb
      (colimit.isColimit ((OpenNhds.inclusion x).op ⋙ R))).fac _
      (op ⟨U, h⟩))) b

set_option backward.isDefEq.respectTransparency false in
private def germDerivation (D : M.Derivation' φ) :
    (ModuleCat.of (R.stalk x) ((modulePresheaf M).stalk x)).Derivation
      ((stalkFunctor CommRingCat x).map φ) :=
  ModuleCat.Derivation.mk (derivationAdditiveMap φ x D)
    (fun a b => map_add (derivationAdditiveMap φ x D).hom a b)
    (by
      intro a b
      obtain ⟨U, hU, a', rfl⟩ := R.exists_germ_eq a
      obtain ⟨V, hVU, hV, b', rfl⟩ := R.exists_le_germ_eq b hU
      rw [← R.germ_res_apply (homOfLE hVU) x hV a']
      simp only [← map_mul, derivationAdditiveMap_germ, D.d_mul, map_add,
        PresheafOfModules.germ_smul])
    (by
      intro a
      obtain ⟨U, h, a', rfl⟩ := A.exists_germ_eq a
      have eq := TopCat.Presheaf.stalkFunctor_map_germ_apply U x h φ a'
      erw [eq, derivationAdditiveMap_germ, Derivation'.d_app, map_zero])

private abbrev diffPresheaf := relativeDifferentials' φ
private abbrev stalkRingMap := (stalkFunctor CommRingCat x).map φ

private lemma stalkSquare (U : Opens Y) (h : x ∈ U) :
    A.germ U x h ≫ stalkRingMap φ x = φ.app (op U) ≫ R.germ U x h :=
  TopCat.Presheaf.stalkFunctor_map_germ _ _ _ _

private abbrev diffToStalk (U : Opens Y) (h : x ∈ U) :=
  CommRingCat.KaehlerDifferential.map (stalkSquare φ x U h)

set_option backward.isDefEq.respectTransparency false in
private def differentialStalkAddMap :
    (modulePresheaf (diffPresheaf φ)).stalk x ⟶
      AddCommGrpCat.of (CommRingCat.KaehlerDifferential (stalkRingMap φ x)) :=
  colimit.desc ((OpenNhds.inclusion x).op ⋙ modulePresheaf (diffPresheaf φ))
    { pt := AddCommGrpCat.of (CommRingCat.KaehlerDifferential (stalkRingMap φ x))
      ι :=
        { app U := AddCommGrpCat.ofHom (diffToStalk φ x U.unop.1 U.unop.2).hom.toAddMonoidHom
          naturality U V i := by
            let W := U.unop.1
            let W' := V.unop.1
            let j : op W ⟶ op W' := (OpenNhds.inclusion x).op.map i
            have he : (diffPresheaf φ).map j ≫
                (ModuleCat.restrictScalars (R.map j).hom).map (diffToStalk φ x W' V.unop.2) =
                diffToStalk φ x W U.unop.2 ≫
                  (ModuleCat.restrictScalarsComp' (R.map j).hom (R.germ W' x V.unop.2).hom
                    (R.germ W x U.unop.2).hom
                      (congrArg CommRingCat.Hom.hom (R.germ_res' j x V.unop.2).symm)).hom.app _ := by
              apply CommRingCat.KaehlerDifferential.ext
              intro b
              change diffToStalk φ x W' V.unop.2 ((diffPresheaf φ).map j
                (CommRingCat.KaehlerDifferential.d b)) =
                  diffToStalk φ x W U.unop.2 (CommRingCat.KaehlerDifferential.d b)
              erw [relativeDifferentials'_map_d φ j b, CommRingCat.KaehlerDifferential.map_d,
                CommRingCat.KaehlerDifferential.map_d, TopCat.Presheaf.germ_res_apply']
              rfl
            ext m
            exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom he) m } }

set_option backward.isDefEq.respectTransparency false in
private lemma differentialStalkAddMap_germ (U : Opens Y) (h : x ∈ U)
    (m : (diffPresheaf φ).obj (op U)) :
    differentialStalkAddMap φ x ((modulePresheaf (diffPresheaf φ)).germ U x h m) =
      diffToStalk φ x U h m :=
  by
    unfold differentialStalkAddMap TopCat.Presheaf.germ
    erw [← ConcreteCategory.comp_apply, colimit.ι_desc]
    rfl

set_option backward.isDefEq.respectTransparency false in
private def differentialStalkMap :
    ModuleCat.of (R.stalk x) ((modulePresheaf (diffPresheaf φ)).stalk x) ⟶
      CommRingCat.KaehlerDifferential (stalkRingMap φ x) :=
  ModuleCat.ofHom
    { toFun := differentialStalkAddMap φ x
      map_add' := map_add (differentialStalkAddMap φ x).hom
      map_smul' := by
        intro a m
        obtain ⟨U, h, r, s, rfl, rfl⟩ := common_germs x (modulePresheaf (diffPresheaf φ)) a m
        rw [← PresheafOfModules.germ_smul (diffPresheaf φ),
          differentialStalkAddMap_germ, differentialStalkAddMap_germ]
        exact (diffToStalk φ x U h).hom.map_smul r s }

set_option backward.isDefEq.respectTransparency false in
private lemma differentialStalkMap_d (U : Opens Y) (h : x ∈ U) (b : R.obj (op U)) :
    differentialStalkMap φ x ((modulePresheaf (diffPresheaf φ)).germ U x h ((derivation' φ).d b)) =
      CommRingCat.KaehlerDifferential.d (R.germ U x h b) := by
  change differentialStalkAddMap φ x ((modulePresheaf (diffPresheaf φ)).germ U x h
    (CommRingCat.KaehlerDifferential.d b)) = _
  rw [differentialStalkAddMap_germ, CommRingCat.KaehlerDifferential.map_d]
  rfl

set_option backward.isDefEq.respectTransparency false in
private def differentialStalkIso :
    ModuleCat.of (R.stalk x) ((modulePresheaf (diffPresheaf φ)).stalk x) ≅
      CommRingCat.KaehlerDifferential (stalkRingMap φ x) where
  hom := differentialStalkMap φ x
  inv := (germDerivation φ x (derivation' φ)).desc
  hom_inv_id := by
    ext m : 2
    obtain ⟨U, h, m, rfl⟩ := (modulePresheaf (diffPresheaf φ)).exists_germ_eq m
    let N := (ModuleCat.restrictScalars (R.germ U x h).hom).obj
      (ModuleCat.of (R.stalk x) ((modulePresheaf (diffPresheaf φ)).stalk x))
    let germ : CommRingCat.KaehlerDifferential (φ.app (op U)) ⟶ N :=
      ModuleCat.ofHom (Y := N)
        { toFun := (modulePresheaf (diffPresheaf φ)).germ U x h
          map_add' := map_add ((modulePresheaf (diffPresheaf φ)).germ U x h).hom
          map_smul' := PresheafOfModules.germ_smul (diffPresheaf φ) x U h }
    have he : diffToStalk φ x U h ≫ (ModuleCat.restrictScalars (R.germ U x h).hom).map
        (germDerivation φ x (derivation' φ)).desc = germ := by
      apply CommRingCat.KaehlerDifferential.ext
      intro b
      change (germDerivation φ x (derivation' φ)).desc
        (diffToStalk φ x U h (CommRingCat.KaehlerDifferential.d b)) =
        (modulePresheaf (diffPresheaf φ)).germ U x h ((derivation' φ).d b)
      rw [CommRingCat.KaehlerDifferential.map_d, ModuleCat.Derivation.desc_d]
      exact derivationAdditiveMap_germ φ x (derivation' φ) U h b
    change (germDerivation φ x (derivation' φ)).desc
      (differentialStalkAddMap φ x ((modulePresheaf (diffPresheaf φ)).germ U x h m)) = _
    rw [differentialStalkAddMap_germ]
    change _ = germ m
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom he) m
  inv_hom_id := by
    apply CommRingCat.KaehlerDifferential.ext
    intro b
    obtain ⟨U, h, b, rfl⟩ := R.exists_germ_eq b
    rw [ModuleCat.comp_apply, ModuleCat.Derivation.desc_d]
    change differentialStalkMap φ x (derivationAdditiveMap φ x (derivation' φ)
      (R.germ U x h b)) = _
    rw [derivationAdditiveMap_germ, differentialStalkMap_d]
    rfl

end Stalks


section SchemeStalks

variable {X S : Scheme.{u}} (f : X ⟶ S)

private abbrev inverseImageUnit :
    S.presheaf ⟶ (TopCat.Presheaf.pushforward CommRingCat f.base).obj
      (inverseImageStructurePresheaf f) :=
  ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat f.base).unit.app S.sheaf).hom

set_option backward.isDefEq.respectTransparency false in
private lemma inverseImageUnit_comp (V : S.Opens) :
    (inverseImageUnit f).app (op V) ≫
      (relativeStructureMap f).app (op (f ⁻¹ᵁ V)) = f.app V := by
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} f.base
  let c : S.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat.{u} f.base).obj X.sheaf := ⟨f.c⟩
  let a := (adj.homEquiv S.sheaf X.sheaf).symm c
  have h : adj.unit.app S.sheaf ≫ (TopCat.Sheaf.pushforward CommRingCat f.base).map a = c := by
    exact (adj.homEquiv_unit S.sheaf X.sheaf a).symm.trans ((adj.homEquiv S.sheaf X.sheaf).apply_symm_apply c)
  exact NatTrans.congr_app (congrArg (fun k => k.hom) h) (op V)

set_option backward.isDefEq.respectTransparency false in
private def inverseImageStalkIso (x : X) :
    S.presheaf.stalk (f x) ≅ (inverseImageStructurePresheaf f).stalk x :=
  let P := (TopCat.Presheaf.pullback CommRingCat f.base).obj S.presheaf
  haveI := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x CommRingCat P
  TopCat.Presheaf.stalkPullbackIso CommRingCat f.base S.presheaf x ≪≫
    asIso ((stalkFunctor CommRingCat x).map
      (CategoryTheory.toSheafify (Opens.grothendieckTopology X) P)) ≪≫
    (stalkFunctor CommRingCat x).mapIso
      ((TopCat.Sheaf.forget CommRingCat X.carrier).mapIso
        ((TopCat.Sheaf.pullbackIso CommRingCat f.base).app S.sheaf).symm)

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
private lemma inverseImageStalkIso_germ (x : X) (V : S.Opens) (hV : f x ∈ V) :
    S.presheaf.germ V (f x) hV ≫ (inverseImageStalkIso f x).hom =
      (inverseImageUnit f).app (op V) ≫ (inverseImageStructurePresheaf f).germ (f ⁻¹ᵁ V) x hV := by
  let F := TopCat.Sheaf.pullbackIso CommRingCat.{u} f.base
  let e := F.app S.sheaf
  have h := Adjunction.unit_leftAdjointUniq_hom_app
    (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} f.base)
    (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (Opens.map f.base)
      CommRingCat (Opens.grothendieckTopology S) (Opens.grothendieckTopology X)) S.sheaf
  have hu := NatTrans.congr_app (congrArg (fun k => k.hom) h) (op V)
  change (inverseImageUnit f).app (op V) ≫ e.hom.hom.app (op (f ⁻¹ᵁ V)) =
    ((TopCat.Presheaf.pullbackPushforwardAdjunction CommRingCat f.base).unit.app S.presheaf).app
      (op V) ≫ (CategoryTheory.toSheafify (Opens.grothendieckTopology X)
        ((TopCat.Presheaf.pullback CommRingCat f.base).obj S.presheaf)).app (op (f ⁻¹ᵁ V)) at hu
  simp only [inverseImageStalkIso, Iso.trans_hom, asIso_hom, Functor.mapIso_hom, Iso.symm_hom,
    TopCat.Presheaf.stalkPullbackIso]
  erw [TopCat.Presheaf.germ_stalkPullbackHom_assoc, TopCat.Presheaf.stalkFunctor_map_germ_assoc]
  change _ ≫ _ ≫ _ ≫ (stalkFunctor CommRingCat x).map e.inv.hom = _
  erw [TopCat.Presheaf.stalkFunctor_map_germ (f ⁻¹ᵁ V) x hV e.inv.hom]
  change _ ≫ _ ≫ e.inv.hom.app (op (f ⁻¹ᵁ V)) ≫ _ = _
  rw [← Category.assoc _ _ (e.inv.hom.app _ ≫ _), ← hu]
  simp only [Category.assoc]
  have he := NatTrans.congr_app (congrArg (fun k => k.hom) e.hom_inv_id) (op (f ⁻¹ᵁ V))
  change e.hom.hom.app (op (f ⁻¹ᵁ V)) ≫ e.inv.hom.app (op (f ⁻¹ᵁ V)) = 𝟙 _ at he
  rw [← Category.assoc (e.hom.hom.app _) (e.inv.hom.app _), he, Category.id_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
private lemma inverseImageStalkIso_comp (x : X) :
    (inverseImageStalkIso f x).hom ≫ (stalkFunctor CommRingCat x).map (relativeStructureMap f) =
      f.stalkMap x := by
  apply S.presheaf.stalk_hom_ext
  intro V hV
  erw [inverseImageStalkIso_germ_assoc, TopCat.Presheaf.stalkFunctor_map_germ,
    ← Category.assoc, inverseImageUnit_comp, f.germ_stalkMap]


private abbrev sheafificationUnit {X : Scheme.{u}} (P : X.PresheafOfModules) :
    P ⟶ ((sheafifyModules X).obj P).val :=
  PresheafOfModules.sheafificationHomEquiv (𝟙 X.ringCatSheaf.obj) (𝟙 _)

set_option backward.isDefEq.respectTransparency false in
private def moduleStalkMap {Y : TopCat.{u}} {R : Y.Presheaf CommRingCat.{u}}
    {P Q : PresheafOfModulesOfCommRing.{u} R} (a : P ⟶ Q) (x : Y) :
    ModuleCat.of (R.stalk x) ((modulePresheaf P).stalk x) ⟶
    ModuleCat.of (R.stalk x) ((modulePresheaf Q).stalk x) :=
  let k : (modulePresheaf P).stalk x ⟶ (modulePresheaf Q).stalk x :=
    (stalkFunctor Ab x).map ((PresheafOfModules.toPresheaf _).map a)
  ModuleCat.ofHom
    { toFun := k
      map_add' := map_add k.hom
      map_smul' := by
        intro r m
        obtain ⟨U, h, r, m, rfl, rfl⟩ := common_germs x (modulePresheaf P) r m
        change k (R.germ U x h r • (modulePresheaf P).germ U x h m) =
          R.germ U x h r • k ((modulePresheaf P).germ U x h m)
        erw [← PresheafOfModules.germ_smul P, TopCat.Presheaf.stalkFunctor_map_germ_apply,
          TopCat.Presheaf.stalkFunctor_map_germ_apply]
        let m' : PresheafOfModulesOfCommRing.obj (R := R) P (op U) := m
        change (modulePresheaf Q).germ U x h (a.app (op U) (r • m')) =
          R.germ U x h r • (modulePresheaf Q).germ U x h (a.app (op U) m')
        rw [(a.app (op U)).hom.map_smul]
        exact PresheafOfModules.germ_smul Q x U h r _ }

set_option backward.isDefEq.respectTransparency false in
private def differentialSheafificationStalkIso (x : X) :
    ModuleCat.of (X.presheaf.stalk x) ((modulePresheaf (relativeDifferentialsPresheaf f)).stalk x) ≅
    ModuleCat.of (X.presheaf.stalk x) ((modulePresheaf (R := X.presheaf) (relativeDifferentials f).val).stalk x) := by
  let η := sheafificationUnit (relativeDifferentialsPresheaf f)
  let a := moduleStalkMap (R := X.presheaf) η x
  have h := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x Ab
    (modulePresheaf (relativeDifferentialsPresheaf f))
  have : IsIso a := (ConcreteCategory.isIso_iff_bijective a).mpr
    (ConcreteCategory.bijective_of_isIso ((stalkFunctor Ab x).map
      (CategoryTheory.toSheafify (Opens.grothendieckTopology X)
        (modulePresheaf (relativeDifferentialsPresheaf f)))))
  exact asIso a

set_option backward.isDefEq.respectTransparency false in
private lemma differentialSheafificationStalkIso_hom_d (x : X) (U : X.Opens) (hx : x ∈ U)
    (b : Γ(X, U)) :
    (differentialSheafificationStalkIso f x).hom
      ((modulePresheaf (relativeDifferentialsPresheaf f)).germ U x hx
        ((derivation' (relativeStructureMap f)).d b)) =
      (relativeDifferentials f).presheaf.germ U x hx ((relativeDifferential f).d b) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx
    ((PresheafOfModules.toPresheaf _).map (sheafificationUnit (relativeDifferentialsPresheaf f))) _

set_option backward.isDefEq.respectTransparency false in
private def differentialStalkComparison (x : X) :
    ModuleCat.of (X.presheaf.stalk x) ((modulePresheaf (R := X.presheaf) (relativeDifferentials f).val).stalk x) ≅
      CommRingCat.KaehlerDifferential (f.stalkMap x) :=
  let e := inverseImageStalkIso f x
  let g := (stalkFunctor CommRingCat x).map (relativeStructureMap f)
  letI := e.hom.hom.toAlgebra
  have h : IsLocalization (⊥ : Submonoid (S.presheaf.stalk (f x)))
      ((inverseImageStructurePresheaf f).stalk x) :=
    IsLocalization.of_le_isUnit_of_bijective
      (by
        rintro _ ⟨s, hs, rfl⟩
        have : s = 1 := by simpa using hs
        simp [this])
      (ConcreteCategory.bijective_of_isIso e.hom)
  (differentialSheafificationStalkIso f x).symm ≪≫
    differentialStalkIso (relativeStructureMap f) x ≪≫
    (localizedBaseIso e.hom g ⊥ h).symm ≪≫
    eqToIso (congrArg CommRingCat.KaehlerDifferential (inverseImageStalkIso_comp f x))

private lemma transport_d {A B : CommRingCat.{u}} {g h : A ⟶ B} (e : g = h) (b : B) :
    (eqToHom (congrArg CommRingCat.KaehlerDifferential e)) (CommRingCat.KaehlerDifferential.d b) =
      CommRingCat.KaehlerDifferential.d b := by
  subst h
  simp

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
private lemma differentialStalkComparison_d (x : X) (U : X.Opens) (hx : x ∈ U)
    (b : Γ(X, U)) :
    (differentialStalkComparison f x).hom
      ((relativeDifferentials f).presheaf.germ U x hx ((relativeDifferential f).d b)) =
    CommRingCat.KaehlerDifferential.d (X.presheaf.germ U x hx b) := by
  let e := differentialSheafificationStalkIso f x
  let m := (modulePresheaf (relativeDifferentialsPresheaf f)).germ U x hx
        ((derivation' (relativeStructureMap f)).d b)
  have he : e.inv ((relativeDifferentials f).presheaf.germ U x hx ((relativeDifferential f).d b)) =
      m := by
    exact congrArg e.inv (differentialSheafificationStalkIso_hom_d f x U hx b).symm |>.trans
      (e.toLinearEquiv.symm_apply_apply m)
  let tr := eqToHom (congrArg CommRingCat.KaehlerDifferential (inverseImageStalkIso_comp f x))
  change tr ((localizedBaseIso _ _ _ _).inv
    (differentialStalkMap (relativeStructureMap f) x
      (e.inv ((relativeDifferentials f).presheaf.germ U x hx ((relativeDifferential f).d b))))) = _
  erw [he, differentialStalkMap_d (relativeStructureMap f) x U hx b]
  refine (congrArg tr (localizedBaseIso_inv_d (inverseImageStalkIso f x).hom
      ((stalkFunctor CommRingCat x).map (relativeStructureMap f)) ⊥ _
      (X.presheaf.germ U x hx b))).trans ?_
  exact transport_d (inverseImageStalkIso_comp f x) _

set_option backward.isDefEq.respectTransparency false in
theorem stalk_differentials_conditional :
    Specs.SchemeFoundations.QuasiCoherentDifferentials.stalk_differentials := by
  intro X S f x
  let e := (differentialStalkComparison f x).toLinearEquiv
  refine ⟨e.toAddEquiv, ?_, differentialStalkComparison_d f x⟩
  intro U hx r m
  change e ((relativeDifferentials f).presheaf.germ U x hx (r • m)) = _
  erw [PresheafOfModules.germ_smul (R := X.presheaf) (relativeDifferentials f).val, e.map_smul]
  rfl

end SchemeStalks

section AffineCharts

variable {X S : Scheme.{u}} {U : X.Opens} {V : S.Opens}

set_option backward.isDefEq.respectTransparency false in
private def chartDerivation (f : X ⟶ S) (h : U ≤ f ⁻¹ᵁ V) :
    (PresheafOfModulesOfCommRing.obj (R := X.presheaf) (relativeDifferentials f).val
      (op U)).Derivation (f.appLE V U h) :=
  ModuleCat.Derivation.mk (relativeDifferential f).d
    (map_add (relativeDifferential f).d) (fun a b => (relativeDifferential f).d_mul a b)
    (fun a => by
      have he : (inverseImageUnit f).app (op V) ≫
          (inverseImageStructurePresheaf f).map (homOfLE h).op ≫
            (relativeStructureMap f).app (op U) = f.appLE V U h := by
        erw [(relativeStructureMap f).naturality, ← Category.assoc, inverseImageUnit_comp]
        rfl
      rw [← he, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
      exact Derivation'.d_app (relativeDifferential f) _)

private abbrev chartImageLe (hU : IsAffineOpen U) (W : (Spec Γ(X, U)).Opens) :
    hU.fromSpec ''ᵁ W ≤ U :=
  (hU.fromSpec.image_le_opensRange W).trans hU.opensRange_fromSpec.le

set_option backward.isDefEq.respectTransparency false in
private lemma chartScalars (hU : IsAffineOpen U) (W : (Spec Γ(X, U)).Opens) :
    (Scheme.ΓSpecIso Γ(X, U)).inv ≫ (Spec Γ(X, U)).presheaf.map W.leTop.op ≫
      (hU.fromSpec.appIso W).inv = X.presheaf.map (homOfLE (chartImageLe hU W)).op := by
  rw [← cancel_mono (hU.fromSpec.appIso W).hom, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE,
    Scheme.Hom.appLE, hU.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
  congr 1

private abbrev chartSections (M : X.Modules) (hU : IsAffineOpen U)
    (W : (Spec Γ(X, U)).Opens) : ModuleCat.{u} Γ(X, U) :=
  (modulesSpecToSheaf.obj (M.restrict hU.fromSpec)).presheaf.obj (op W)

set_option backward.isDefEq.respectTransparency false in
private def chartRes (M : X.Modules) (hU : IsAffineOpen U) (W : (Spec Γ(X, U)).Opens) :
    PresheafOfModulesOfCommRing.obj (R := X.presheaf) M.val (op U) ⟶ chartSections M hU W :=
  ModuleCat.ofHom (Y := chartSections M hU W)
    { toFun := M.presheaf.map (homOfLE (chartImageLe hU W)).op
      map_add' := map_add (M.presheaf.map (homOfLE (chartImageLe hU W)).op).hom
      map_smul' := by
        intro r m
        change M.presheaf.map (homOfLE (chartImageLe hU W)).op (r • m) =
          (hU.fromSpec.appIso W).inv ((Spec Γ(X, U)).presheaf.map W.leTop.op
            ((Scheme.ΓSpecIso Γ(X, U)).inv r)) •
            M.presheaf.map (homOfLE (chartImageLe hU W)).op m
        have he := congrArg (fun k : Γ(X, U) ⟶ Γ(X, hU.fromSpec ''ᵁ W) => k r) (chartScalars hU W)
        exact (PresheafOfModules.map_smul M.val (homOfLE (chartImageLe hU W)).op r m).trans
          (congrArg (fun s : Γ(X, hU.fromSpec ''ᵁ W) => s •
            M.presheaf.map (homOfLE (chartImageLe hU W)).op m) he.symm) }

private lemma chartImageTop (hU : IsAffineOpen U) : hU.fromSpec ''ᵁ ⊤ = U :=
  hU.fromSpec.image_top_eq_opensRange.trans hU.opensRange_fromSpec

set_option backward.isDefEq.respectTransparency false in
private instance (M : X.Modules) (hU : IsAffineOpen U) : IsIso (chartRes M hU ⊤) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  have h := chartImageTop hU
  let e := M.presheaf.mapIso (eqToIso h).op
  exact ConcreteCategory.bijective_of_isIso e.hom

set_option backward.isDefEq.respectTransparency false in
private def affineComparison (f : X ⟶ S) (hU : IsAffineOpen U) (h : U ≤ f ⁻¹ᵁ V) :
    tilde (CommRingCat.KaehlerDifferential (f.appLE V U h)) ⟶
      (relativeDifferentials f).restrict hU.fromSpec :=
  (tilde.adjunction.homEquiv _ _).symm ((chartDerivation f h).desc ≫
    chartRes (relativeDifferentials f) hU ⊤)

set_option backward.isDefEq.respectTransparency false in
private lemma affineComparison_toOpen (f : X ⟶ S) (hU : IsAffineOpen U) (h : U ≤ f ⁻¹ᵁ V)
    (W : (Spec Γ(X, U)).Opens) :
    tilde.toOpen (CommRingCat.KaehlerDifferential (f.appLE V U h)) W ≫
      ((modulesSpecToSheaf.map (affineComparison f hU h)).hom.app (op W)) =
      (chartDerivation f h).desc ≫ chartRes (relativeDifferentials f) hU W := by
  have ht := (tilde.adjunction.homEquiv _ _).apply_symm_apply
    ((chartDerivation f h).desc ≫ chartRes (relativeDifferentials f) hU ⊤)
  change tilde.toOpen _ ⊤ ≫ (modulesSpecToSheaf.map (affineComparison f hU h)).hom.app (op ⊤) =
    (chartDerivation f h).desc ≫ chartRes (relativeDifferentials f) hU ⊤ at ht
  rw [← tilde.toOpen_res _ ⊤ W W.leTop, Category.assoc, NatTrans.naturality, ← Category.assoc,
    ht, Category.assoc]
  congr 1
  ext m
  change (relativeDifferentials f).presheaf.map
      (hU.fromSpec.opensFunctor.op.map W.leTop.op)
      ((relativeDifferentials f).presheaf.map (homOfLE (chartImageLe hU ⊤)).op m) =
    (relativeDifferentials f).presheaf.map (homOfLE (chartImageLe hU W)).op m
  erw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
private lemma affineComparison_d (f : X ⟶ S) (hU : IsAffineOpen U) (h : U ≤ f ⁻¹ᵁ V)
    (W : (Spec Γ(X, U)).Opens) (b : Γ(X, U)) :
    ((affineComparison f hU h).app W)
      (tilde.toOpen (CommRingCat.KaehlerDifferential (f.appLE V U h)) W
        (CommRingCat.KaehlerDifferential.d b)) =
    (relativeDifferential f).d (X.presheaf.map (homOfLE (chartImageLe hU W)).op b) := by
  have he := affineComparison_toOpen f hU h W
  have hb := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom he)
    (CommRingCat.KaehlerDifferential.d b)
  change _ = chartRes (relativeDifferentials f) hU W ((chartDerivation f h).desc
    (CommRingCat.KaehlerDifferential.d b)) at hb
  rw [ModuleCat.Derivation.desc_d] at hb
  refine hb.trans ?_
  exact ((relativeDifferential f).d_map (homOfLE (chartImageLe hU W)).op b).symm

private abbrev chartModule (f : X ⟶ S) (h : U ≤ f ⁻¹ᵁ V) :=
  CommRingCat.KaehlerDifferential (f.appLE V U h)

private lemma chartPointMem (hU : IsAffineOpen U) (p : PrimeSpectrum Γ(X, U)) :
    hU.fromSpec p ∈ U := by
  apply hU.opensRange_fromSpec.le
  exact ⟨p, rfl⟩

set_option backward.isDefEq.respectTransparency false in
private lemma chartStalkSquare (f : X ⟶ S) (h : U ≤ f ⁻¹ᵁ V) (x : X) (hx : x ∈ U) :
    S.presheaf.germ V (f x) (h hx) ≫ f.stalkMap x =
      f.appLE V U h ≫ X.presheaf.germ U x hx := by
  rw [f.germ_stalkMap, Scheme.Hom.appLE, Category.assoc, TopCat.Presheaf.germ_res']

private abbrev chartStalkHom (f : X ⟶ S) (h : U ≤ f ⁻¹ᵁ V) (x : X) (hx : x ∈ U) :=
  CommRingCat.KaehlerDifferential.map (chartStalkSquare f h x hx)

set_option backward.isDefEq.respectTransparency false in
private def chartStalkAddMap (f : X ⟶ S) (hU : IsAffineOpen U) (h : U ≤ f ⁻¹ᵁ V)
    (p : PrimeSpectrum Γ(X, U)) :
    (tilde (chartModule f h)).presheaf.stalk p ⟶
      AddCommGrpCat.of (CommRingCat.KaehlerDifferential (f.stalkMap (hU.fromSpec p))) :=
  (stalkFunctor Ab.{u} p).map ((SheafOfModules.toSheaf _).map (affineComparison f hU h)).hom ≫
    (Scheme.Modules.restrictStalkNatIso hU.fromSpec p).hom.app (relativeDifferentials f) ≫
    AddCommGrpCat.ofHom (differentialStalkComparison f (hU.fromSpec p)).hom.hom.toAddMonoidHom

set_option backward.isDefEq.respectTransparency false in
private lemma chartStalkAddMap_germ (f : X ⟶ S) (hU : IsAffineOpen U) (h : U ≤ f ⁻¹ᵁ V)
    (p : PrimeSpectrum Γ(X, U)) (W : (Spec Γ(X, U)).Opens) (hp : p ∈ W)
    (m : Γ(tilde (chartModule f h), W)) :
    chartStalkAddMap f hU h p ((tilde (chartModule f h)).presheaf.germ W p hp m) =
      (differentialStalkComparison f (hU.fromSpec p)).hom ((relativeDifferentials f).presheaf.germ
        (hU.fromSpec ''ᵁ W) (hU.fromSpec p) (by simpa using hp) ((affineComparison f hU h).app W m)) := by
  let M := relativeDifferentials f
  let a := affineComparison f hU h
  let nat := (SheafOfModules.toSheaf.{u} _ |>.map a).hom
  let v := (Scheme.Modules.restrictStalkNatIso hU.fromSpec p).hom.app M
  let e := differentialStalkComparison f (hU.fromSpec p)
  change e.hom (v (((stalkFunctor Ab.{u} p).map nat)
    ((tilde (chartModule f h)).presheaf.germ W p hp m))) = _
  have hm := TopCat.Presheaf.stalkFunctor_map_germ_apply W p hp nat m
  have hs := Scheme.Modules.germ_restrictStalkNatIso_hom_app hU.fromSpec p M hp
  have eq := DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom hs) (a.app W m)
  exact (congrArg (fun z => e.hom (v z)) hm).trans (congrArg e.hom eq)

private abbrev chartDifferentialsAtPoint (f : X ⟶ S) (hU : IsAffineOpen U)
    (p : PrimeSpectrum Γ(X, U)) :=
  (ModuleCat.restrictScalars (X.presheaf.germ U (hU.fromSpec p) (chartPointMem hU p)).hom).obj
    (CommRingCat.KaehlerDifferential (f.stalkMap (hU.fromSpec p)))

open private germₗ from Mathlib.AlgebraicGeometry.StructureSheaf

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
private lemma chartStalkAddMap_smul_germ (f : X ⟶ S) (hU : IsAffineOpen U) (h : U ≤ f ⁻¹ᵁ V)
    (p : PrimeSpectrum Γ(X, U)) (W : (Spec Γ(X, U)).Opens) (hp : p ∈ W)
    (r : Γ(X, U)) (s : Γ(tilde (chartModule f h), W)) :
    chartStalkAddMap f hU h p (r • (tilde (chartModule f h)).presheaf.germ W p hp s) =
      (X.presheaf.germ U (hU.fromSpec p) (chartPointMem hU p) r) •
        chartStalkAddMap f hU h p ((tilde (chartModule f h)).presheaf.germ W p hp s) := by
  let K := chartModule f h
  let t : (modulesSpecToSheaf.obj (tilde K)).presheaf.obj (op W) := s
  let e := (tilde.modulesSpecToSheafIso K).app (op W)
  have ht : r • ((tilde K).presheaf.germ W p hp s) =
      (tilde K).presheaf.germ W p hp (r • t) := by
    have ht := e.hom.hom.map_smul r t
    change (r • t : Γ(tilde K, W)) = _ at ht
    erw [ht]
    exact ((germₗ K W p hp).map_smul r (e.hom t)).symm
  erw [ht, chartStalkAddMap_germ, chartStalkAddMap_germ]
  let M := relativeDifferentials f
  let q := hU.fromSpec p
  let W' := hU.fromSpec ''ᵁ W
  have hq : q ∈ W' := by simpa [q, W'] using hp
  let i := homOfLE (chartImageLe hU W)
  let j := X.presheaf.map i.op
  let a := ((modulesSpecToSheaf.map (affineComparison f hU h)).hom.app (op W))
  let v : PresheafOfModulesOfCommRing.obj (R := X.presheaf) M.val (op W') := a t
  have hr :
      (hU.fromSpec.appIso W).inv ((Spec Γ(X, U)).presheaf.map W.leTop.op
        ((Scheme.ΓSpecIso Γ(X, U)).inv r)) = j r :=
    congrArg (fun k : Γ(X, U) ⟶ Γ(X, W') => k r) (chartScalars hU W)
  have ha : (affineComparison f hU h).app W (r • t) = j r • v :=
    (a.hom.map_smul r t).trans (congrArg (fun c : Γ(X, W') => c • v) hr)
  let l := (differentialStalkComparison f q).hom.hom
  let gg := (modulePresheaf (R := X.presheaf) M.val).germ W' q hq
  change l (gg ((affineComparison f hU h).app W (r • t))) =
    X.presheaf.germ U q (chartPointMem hU p) r • l (gg v)
  calc
    _ = l (gg (j r • v)) := congrArg (fun z => l (gg z)) ha
    _ = l ((X.presheaf.germ W' q hq (j r)) • gg v) :=
      congrArg l (PresheafOfModules.germ_smul (R := X.presheaf) M.val q W' hq (j r) v)
    _ = X.presheaf.germ W' q hq (j r) • l (gg v) := l.map_smul _ _
    _ = _ := congrArg (fun c : X.presheaf.stalk q => c • l (gg v))
      (X.presheaf.germ_res_apply i q hq r)

set_option backward.isDefEq.respectTransparency false in
private def chartStalkLinearMap (f : X ⟶ S) (hU : IsAffineOpen U) (h : U ≤ f ⁻¹ᵁ V)
    (p : PrimeSpectrum Γ(X, U)) :
    ModuleCat.of Γ(X, U) ((tilde (chartModule f h)).presheaf.stalk p) ⟶
      chartDifferentialsAtPoint f hU p :=
  ModuleCat.ofHom (Y := chartDifferentialsAtPoint f hU p)
    { toFun := chartStalkAddMap f hU h p
      map_add' := map_add (chartStalkAddMap f hU h p).hom
      map_smul' := by
        intro r m
        obtain ⟨W, hp, s, rfl⟩ := (tilde (chartModule f h)).presheaf.exists_germ_eq m
        exact chartStalkAddMap_smul_germ f hU h p W hp r s }


set_option backward.isDefEq.respectTransparency false in
private lemma chartStalkLinearMap_comp (f : X ⟶ S) (hU : IsAffineOpen U) (h : U ≤ f ⁻¹ᵁ V)
    (p : PrimeSpectrum Γ(X, U)) :
    tilde.toStalk (chartModule f h) p ≫ chartStalkLinearMap f hU h p =
      chartStalkHom f h (hU.fromSpec p) (chartPointMem hU p) := by
  apply CommRingCat.KaehlerDifferential.ext
  intro b
  change chartStalkAddMap f hU h p ((tilde (chartModule f h)).presheaf.germ ⊤ p trivial
    (tilde.toOpen (chartModule f h) ⊤ (CommRingCat.KaehlerDifferential.d b))) = _
  erw [chartStalkAddMap_germ, affineComparison_d, differentialStalkComparison_d,
    X.presheaf.germ_res_apply (homOfLE (chartImageLe hU ⊤)), CommRingCat.KaehlerDifferential.map_d]

set_option backward.isDefEq.respectTransparency false in
private lemma affineComparison_isIso (f : X ⟶ S) (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (h : U ≤ f ⁻¹ᵁ V) : IsIso (affineComparison f hU h) := by
  let F := SheafOfModules.toSheaf.{u} (Spec Γ(X, U)).ringCatSheaf
  haveI : F.ReflectsIsomorphisms := inferInstanceAs
    ((SheafOfModules.toSheaf.{u} (Spec Γ(X, U)).ringCatSheaf).ReflectsIsomorphisms)
  suffices IsIso (F.map (affineComparison f hU h)) from
    isIso_of_reflects_iso _ F
  apply (TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso _).mpr
  intro p
  let x := hU.fromSpec p
  let hx := chartPointMem hU p
  let P := p.asIdeal.primeCompl
  let T := (hV.primeIdealOf ⟨f x, h hx⟩).asIdeal.primeCompl
  let k := chartStalkHom f h x hx
  haveI : IsLocalizedModule P k.hom :=
    localization_differentials_conditional (chartStalkSquare f h x hx) T P
      (hV.isLocalization_stalk ⟨f x, h hx⟩) (hU.isLocalization_stalk' p hx)
  let i := tilde.toStalk (chartModule f h) p
  let e := IsLocalizedModule.linearEquiv P i.hom k.hom
  let j := chartStalkLinearMap f hU h p
  have he : j.hom = e.toLinearMap := by
    apply IsLocalizedModule.linearMap_ext P i.hom k.hom
    have hs := congrArg ModuleCat.Hom.hom (chartStalkLinearMap_comp f hU h p)
    ext m
    exact (DFunLike.congr_fun hs m).trans (IsLocalizedModule.linearEquiv_apply P i.hom k.hom m).symm
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  have hb : Function.Bijective (chartStalkAddMap f hU h p) := by
    change Function.Bijective j.hom
    rw [he]
    exact e.bijective
  have hc := ConcreteCategory.bijective_of_isIso
    ((Scheme.Modules.restrictStalkNatIso hU.fromSpec p).hom.app (relativeDifferentials f))
  have hd := (differentialStalkComparison f x).toLinearEquiv.bijective
  exact ((hd.comp hc).of_comp_iff' _).mp hb

set_option backward.isDefEq.respectTransparency false in
theorem affine_restriction_conditional :
    Specs.SchemeFoundations.QuasiCoherentDifferentials.affine_restriction := by
  intro X S f U V hU hV h
  haveI := affineComparison_isIso f hU hV h
  exact ⟨asIso (affineComparison f hU h), affineComparison_d f hU h⟩

set_option backward.isDefEq.respectTransparency false in
theorem affine_sections_conditional :
    Specs.SchemeFoundations.QuasiCoherentDifferentials.affine_sections := by
  intro X S f U V hU hV h
  let k := (chartDerivation f h).desc
  haveI := affineComparison_isIso f hU hV h
  have hk : IsIso (k ≫ chartRes (relativeDifferentials f) hU ⊤) := by
    have he := affineComparison_toOpen f hU h ⊤
    erw [← he]
    haveI : IsIso ((modulesSpecToSheaf.map (affineComparison f hU h)).hom) :=
      inferInstanceAs (IsIso
        ((TopCat.Sheaf.forget _ _).map (modulesSpecToSheaf.map (affineComparison f hU h))))
    infer_instance
  have : IsIso k := IsIso.of_isIso_comp_right _ (chartRes (relativeDifferentials f) hU ⊤)
  exact ⟨asIso k, ModuleCat.Derivation.desc_d _⟩

set_option backward.isDefEq.respectTransparency false in
theorem quasicoherent_conditional
    (test : Specs.SchemeFoundations.QuasiCoherentAffineTest.module_affine_test.{u}) :
    Specs.SchemeFoundations.QuasiCoherentDifferentials.quasicoherent.{u} := by
  intro X S f
  have charts (x : X) : ∃ (U : X.Opens) (V : S.Opens),
      x ∈ U ∧ IsAffineOpen U ∧ IsAffineOpen V ∧ U ≤ f ⁻¹ᵁ V := by
    obtain ⟨V, hV, hxV, _⟩ := exists_isAffineOpen_mem_and_subset
      (x := f x) (U := ⊤) trivial
    obtain ⟨U, hU, hxU, hi⟩ := exists_isAffineOpen_mem_and_subset
      (x := x) (U := f ⁻¹ᵁ V) hxV
    exact ⟨U, V, hxU, hU, hV, hi⟩
  choose U V hxU hU hV hi using charts
  apply (test X (relativeDifferentials f)).1.mpr
  refine ⟨X, U, ?_, hU, ?_⟩
  · apply IsOpenCover.mk
    apply top_unique
    intro x _
    exact Opens.mem_iSup.mpr ⟨x, hxU x⟩
  · intro x
    obtain ⟨e, _⟩ := affine_restriction_conditional f (U x) (V x) (hU x) (hV x) (hi x)
    exact ⟨chartModule f (hi x), ⟨e⟩⟩

end AffineCharts

end

end SchemeFoundations.QuasiCoherentDifferentials

universe v8_closure_5612ae3b3c7dc351_u0
theorem _root_.«SchemeFoundations».«QuasiCoherentDifferentials».«affine_restriction» : _root_.«Specs».«SchemeFoundations».«QuasiCoherentDifferentials».«affine_restriction».{v8_closure_5612ae3b3c7dc351_u0} :=
  @_root_.«SchemeFoundations».«QuasiCoherentDifferentials».«affine_restriction_conditional».{v8_closure_5612ae3b3c7dc351_u0}
theorem _root_.«SchemeFoundations».«QuasiCoherentDifferentials».«affine_restriction_compatibility» : _root_.«Specs».«SchemeFoundations».«QuasiCoherentDifferentials».«affine_restriction_compatibility».{v8_closure_5612ae3b3c7dc351_u0} :=
  @_root_.«SchemeFoundations».«QuasiCoherentDifferentials».«affine_restriction_compatibility_conditional».{v8_closure_5612ae3b3c7dc351_u0}
theorem _root_.«SchemeFoundations».«QuasiCoherentDifferentials».«affine_sections» : _root_.«Specs».«SchemeFoundations».«QuasiCoherentDifferentials».«affine_sections».{v8_closure_5612ae3b3c7dc351_u0} :=
  @_root_.«SchemeFoundations».«QuasiCoherentDifferentials».«affine_sections_conditional».{v8_closure_5612ae3b3c7dc351_u0}
theorem _root_.«SchemeFoundations».«QuasiCoherentDifferentials».«localization_differentials» : _root_.«Specs».«SchemeFoundations».«QuasiCoherentDifferentials».«localization_differentials».{v8_closure_5612ae3b3c7dc351_u0} :=
  @_root_.«SchemeFoundations».«QuasiCoherentDifferentials».«localization_differentials_conditional».{v8_closure_5612ae3b3c7dc351_u0}
theorem _root_.«SchemeFoundations».«QuasiCoherentDifferentials».«quasicoherent» : _root_.«Specs».«SchemeFoundations».«QuasiCoherentDifferentials».«quasicoherent».{v8_closure_5612ae3b3c7dc351_u0} :=
  @_root_.«SchemeFoundations».«QuasiCoherentDifferentials».«quasicoherent_conditional».{v8_closure_5612ae3b3c7dc351_u0} (@_root_.«SchemeFoundations».«QuasiCoherentAffineTest».«module_affine_test».{v8_closure_5612ae3b3c7dc351_u0})
theorem _root_.«SchemeFoundations».«QuasiCoherentDifferentials».«stalk_differentials» : _root_.«Specs».«SchemeFoundations».«QuasiCoherentDifferentials».«stalk_differentials».{v8_closure_5612ae3b3c7dc351_u0} :=
  @_root_.«SchemeFoundations».«QuasiCoherentDifferentials».«stalk_differentials_conditional».{v8_closure_5612ae3b3c7dc351_u0}

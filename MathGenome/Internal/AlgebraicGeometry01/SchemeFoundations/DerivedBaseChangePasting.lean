import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.DerivedBaseChangePasting
import MathGenome.Internal.AdvancedHomologicalAlgebra.AdvancedHomologicalAlgebra.LieHochschildSerre
import Mathlib.Tactic.CategoryTheory.Slice

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Category CategoryTheory.Functor
  CategoryTheory.Limits Opposite
open Specs.SchemeFoundations.DerivedSchemeSections
open Specs.SchemeFoundations.DerivedBaseChangePasting
open AdvancedHomologicalAlgebra.LieHochschildSerre (composition_unit_on_complex)

universe u

namespace SchemeFoundations.DerivedBaseChangePasting

attribute [local instance] HasDerivedCategory.standard

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local notation "P" => Scheme.Modules.pushforward
private abbrev derivedPush {X Y : Scheme.{u}} (f : X ⟶ Y) :=
  (P f).rightDerivedFunctorPlus
local notation "R" => derivedPush
local notation "C" => Functor.mapCochainComplexPlus
local notation "Q" => DerivedCategory.Plus.Q
local notation "S₀" => DerivedCategory.Plus.singleFunctor
local notation "η" => Functor.rightDerivedFunctorPlusUnit

variable {W X Y Z : Scheme.{u}}

/-- Transport derived pushforward along equality of scheme morphisms. -/
private def pushCongr {a b : X ⟶ Y} (h : a = b) : R a ≅ R b :=
  derivedIso (Scheme.Modules.pushforwardCongr h)

@[simp]
private lemma pushCongr_rfl (a : X ⟶ Y) : pushCongr (rfl : a = a) = Iso.refl _ := by
  have h : Scheme.Modules.pushforwardCongr (rfl : a = a) = Iso.refl _ := by
    apply Iso.ext
    apply NatTrans.ext
    funext M
    apply Scheme.Modules.hom_ext
    intro U
    simp
  apply Iso.ext
  simp [pushCongr, h, derivedIso]

private lemma pushCongr_trans {a b c : X ⟶ Y} (h : a = b) (k : b = c)
    (K : DerivedCategory.Plus X.Modules) :
    (pushCongr h).hom.app K ≫ (pushCongr k).hom.app K = (pushCongr (h.trans k)).hom.app K := by
  subst b c
  simp [pushCongr_rfl]

@[reassoc]
private lemma merge_congr_left {a a' : W ⟶ X} (h : a = a') (b : X ⟶ Y)
    (K : DerivedCategory.Plus W.Modules) :
    (R b).map ((pushCongr h).hom.app K) ≫ (mergePushforward a' b).hom.app K =
      (mergePushforward a b).hom.app K ≫
        (pushCongr (congrArg (fun x => x ≫ b) h)).hom.app K := by
  subst a'
  simp only [pushCongr_rfl, Iso.refl_hom, NatTrans.id_app, (R b).map_id, id_comp]
  exact (comp_id _).symm

@[reassoc]
private lemma merge_congr_right (a : W ⟶ X) {b b' : X ⟶ Y} (h : b = b')
    (K : DerivedCategory.Plus W.Modules) :
    (pushCongr h).hom.app ((R a).obj K) ≫ (mergePushforward a b').hom.app K =
      (mergePushforward a b).hom.app K ≫
        (pushCongr (congrArg (fun x => a ≫ x) h)).hom.app K := by
  subst b'
  simp only [pushCongr_rfl, Iso.refl_hom, NatTrans.id_app, id_comp]
  exact (comp_id _).symm

private abbrev compModel (a : X ⟶ Y) (b : Y ⟶ Z) :=
  (Scheme.Modules.pushforwardComp a b).inv.mapCochainComplexPlus

private lemma split_unit (a : X ⟶ Y) (b : Y ⟶ Z) (K : CochainComplex.Plus X.Modules) :
    (η (P (a ≫ b))).app K ≫ (mergePushforward a b).inv.app ((Q).obj K) =
      (Q).map ((compModel a b).app K) ≫
        (η (P b)).app ((C (P a)).obj K) ≫
        (R b).map ((η (P a)).app K) := by
  simp only [mergePushforward, Iso.trans_inv, NatTrans.comp_app, Iso.symm_inv, derivedIso]
  rw [NatTrans.rightDerivedFunctorPlus_fac_app_assoc]
  exact congrArg (fun t => (Q).map ((compModel a b).app K) ≫ t)
    (composition_unit_on_complex (P a) (P b) K)

private lemma compModel_assoc (a : W ⟶ X) (b : X ⟶ Y) (c : Y ⟶ Z)
    (I : CochainComplex.Plus W.Modules) :
    (compModel (a ≫ b) c).app I ≫
      (C (P c)).map ((compModel a b).app I) =
    ((Scheme.Modules.pushforwardCongr (Category.assoc a b c)).hom.mapCochainComplexPlus).app I ≫
      (compModel a (b ≫ c)).app I ≫ (compModel b c).app ((C (P a)).obj I) := by
  apply (CochainComplex.Plus.ι _).map_injective
  apply HomologicalComplex.hom_ext
  intro n
  apply Scheme.Modules.hom_ext
  intro U
  change
    (((Scheme.Modules.pushforwardComp (a ≫ b) c).inv.app (I.obj.X n)).app U ≫
      ((P c).map ((Scheme.Modules.pushforwardComp a b).inv.app (I.obj.X n))).app U) =
    ((Scheme.Modules.pushforwardCongr (Category.assoc a b c)).hom.app (I.obj.X n)).app U ≫
      ((Scheme.Modules.pushforwardComp a (b ≫ c)).inv.app (I.obj.X n)).app U ≫
      ((Scheme.Modules.pushforwardComp b c).inv.app ((P a).obj (I.obj.X n))).app U
  simp

set_option maxHeartbeats 1000000 in
@[reassoc]
private lemma split_assoc (a : W ⟶ X) (b : X ⟶ Y) (c : Y ⟶ Z)
    (K : DerivedCategory.Plus W.Modules) :
    (mergePushforward (a ≫ b) c).inv.app K ≫
        (R c).map ((mergePushforward a b).inv.app K) =
      (pushCongr (Category.assoc a b c)).hom.app K ≫
        (mergePushforward a (b ≫ c)).inv.app K ≫
        (mergePushforward b c).inv.app ((R a).obj K) := by
  let F := R ((a ≫ b) ≫ c)
  let G := R a ⋙ R b ⋙ R c
  let α : F ⟶ G := (mergePushforward (a ≫ b) c).inv ≫
    whiskerRight (mergePushforward a b).inv (R c)
  let β : F ⟶ G := (pushCongr (Category.assoc a b c)).hom ≫
    (mergePushforward a (b ≫ c)).inv ≫ whiskerLeft (R a) (mergePushforward b c).inv
  suffices h : α = β by exact congrArg (fun t : F ⟶ G => t.app K) h
  apply Functor.rightDerived_ext (P ((a ≫ b) ≫ c)).rightDerivedFunctorPlus ((η (P ((a ≫ b) ≫ c))))
    (CochainComplex.Plus.quasiIso W.Modules)
  apply NatTrans.ext
  funext I
  change
    _ ≫ ((mergePushforward (a ≫ b) c).inv.app ((Q).obj I) ≫
      (R c).map ((mergePushforward a b).inv.app ((Q).obj I))) =
    _ ≫ ((pushCongr (Category.assoc a b c)).hom.app ((Q).obj I) ≫
      (mergePushforward a (b ≫ c)).inv.app ((Q).obj I) ≫
      (mergePushforward b c).inv.app ((R a).obj ((Q).obj I)))
  have h₁ := split_unit (a ≫ b) c I
  have h₂ := split_unit a b I
  have h₃ := split_unit a (b ≫ c) I
  have h₄ := split_unit b c ((C (P a)).obj I)
  have hn := (η (P c)).naturality ((compModel a b).app I)
  have hn' := (mergePushforward b c).inv.naturality ((η (P a)).app I)
  change (Q).map ((C (P c)).map ((compModel a b).app I)) ≫ _ =
    _ ≫ (R c).map ((Q).map ((compModel a b).app I)) at hn
  change (R (b ≫ c)).map ((η (P a)).app I) ≫
    (mergePushforward b c).inv.app ((R a).obj ((Q).obj I)) =
    (mergePushforward b c).inv.app ((Q).obj ((C (P a)).obj I)) ≫
      (R c).map ((R b).map ((η (P a)).app I)) at hn'
  rw [reassoc_of% h₁]
  rw [← (R c).map_comp, h₂]
  simp only [(R c).map_comp]
  rw [← reassoc_of% hn]
  rw [show (pushCongr (Category.assoc a b c)).hom =
    (Scheme.Modules.pushforwardCongr (Category.assoc a b c)).hom.rightDerivedFunctorPlus from rfl]
  rw [NatTrans.rightDerivedFunctorPlus_fac_app_assoc, reassoc_of% h₃, hn', reassoc_of% h₄]
  have hc := congrArg (fun v => (Q).map v ≫
    (η (P c)).app ((C (P b)).obj ((C (P a)).obj I)) ≫
      (R c).map ((η (P b)).app ((C (P a)).obj I)) ≫
      (R c).map ((R b).map ((η (P a)).app I))) (compModel_assoc a b c I)
  simp only [(Q).map_comp, assoc] at hc
  exact hc

@[reassoc]
private lemma merge_assoc (a : W ⟶ X) (b : X ⟶ Y) (c : Y ⟶ Z)
    (K : DerivedCategory.Plus W.Modules) :
    (R c).map ((mergePushforward a b).hom.app K) ≫
        (mergePushforward (a ≫ b) c).hom.app K ≫
        (pushCongr (Category.assoc a b c)).hom.app K =
      (mergePushforward b c).hom.app ((R a).obj K) ≫
        (mergePushforward a (b ≫ c)).hom.app K := by
  have : IsIso ((R c).map ((mergePushforward a b).inv.app K)) := inferInstance
  apply (cancel_epi ((R c).map ((mergePushforward a b).inv.app K))).mp
  apply (cancel_epi ((mergePushforward (a ≫ b) c).inv.app K)).mp
  erw [← (R c).map_comp_assoc ((mergePushforward a b).inv.app K)
    ((mergePushforward a b).hom.app K), Iso.inv_hom_id_app, (R c).map_id, id_comp,
    Iso.inv_hom_id_app_assoc]
  erw [split_assoc_assoc a b c K, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app, comp_id]

private lemma ordinary_unit_comp (a : X ⟶ Y) (b : Y ⟶ Z) (M : Z.Modules) :
    (Scheme.Modules.pullbackPushforwardAdjunction b).unit.app M ≫
      (P b).map ((Scheme.Modules.pullbackPushforwardAdjunction a).unit.app _) ≫
      (Scheme.Modules.pushforwardComp a b).hom.app _ ≫
      (P (a ≫ b)).map ((Scheme.Modules.pullbackComp a b).hom.app M) =
    (Scheme.Modules.pullbackPushforwardAdjunction (a ≫ b)).unit.app M := by
  have h := unit_conjugateEquiv
    ((Scheme.Modules.pullbackPushforwardAdjunction b).comp
      (Scheme.Modules.pullbackPushforwardAdjunction a))
    (Scheme.Modules.pullbackPushforwardAdjunction (a ≫ b))
    (Scheme.Modules.pullbackComp a b).inv M
  rw [Scheme.Modules.conjugateEquiv_pullbackComp_inv] at h
  simp only [← Category.assoc]
  change (((Scheme.Modules.pullbackPushforwardAdjunction b).comp
      (Scheme.Modules.pullbackPushforwardAdjunction a)).unit.app M ≫
      (Scheme.Modules.pushforwardComp a b).hom.app _) ≫ _ = _
  rw [h, Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_app, (P (a ≫ b)).map_id]
  exact Category.comp_id _

section Stalks

variable {A B D : Type*} [Category* A] [Category* B] [Category* D]
  [Abelian A] [Abelian B] [Abelian D]

private lemma mappedStalk_ι (F : A ⥤ B) [F.Additive] (M : A) :
    (CochainComplex.Plus.ι B).map ((mappedStalk F).hom.app M) =
      (F.mapCochainComplexSingleFunctor 0).inv.app M := by
  let ff := (Functor.FullyFaithful.ofFullyFaithful (CochainComplex.Plus.ι B)).whiskeringRight A
  exact congrArg (fun α => α.app M) (ff.map_preimage (X := F ⋙ stalkComplex B)
    (Y := stalkComplex A ⋙ C F) (F.mapCochainComplexSingleFunctor 0).inv)

private lemma mappedStalk_comp (F : A ⥤ B) (G : B ⥤ D) [F.Additive] [G.Additive]
    (M : A) :
    (mappedStalk G).hom.app (F.obj M) ≫ (C G).map ((mappedStalk F).hom.app M) =
      (mappedStalk (F ⋙ G)).hom.app M := by
  apply (CochainComplex.Plus.ι D).map_injective
  rw [(CochainComplex.Plus.ι D).map_comp, mappedStalk_ι, mappedStalk_ι]
  change _ ≫ (G.mapHomologicalComplex (.up ℤ)).map
    ((CochainComplex.Plus.ι B).map ((mappedStalk F).hom.app M)) = _
  rw [mappedStalk_ι]
  exact (HomologicalComplex.singleMapHomologicalComplex_comp_inv_app
    F G (.up ℤ) 0 M).symm

private lemma mappedStalk_natTrans {F G : A ⥤ B} [F.Additive] [G.Additive]
    (τ : F ⟶ G) (M : A) :
    (mappedStalk F).hom.app M ≫ τ.mapCochainComplexPlus.app ((stalkComplex A).obj M) =
      (stalkComplex B).map (τ.app M) ≫ (mappedStalk G).hom.app M := by
  apply (CochainComplex.Plus.ι B).map_injective
  rw [(CochainComplex.Plus.ι B).map_comp, (CochainComplex.Plus.ι B).map_comp,
    mappedStalk_ι, mappedStalk_ι]
  change
    (F.mapCochainComplexSingleFunctor 0).inv.app M ≫
      (τ.mapHomologicalComplex (.up ℤ)).app ((CochainComplex.singleFunctor A 0).obj M) =
    (CochainComplex.singleFunctor B 0).map (τ.app M) ≫
      (G.mapCochainComplexSingleFunctor 0).inv.app M
  rw [HomologicalComplex.natTransMapHomologicalComplex_app_single_obj]
  simp [Functor.mapCochainComplexSingleFunctor]

end Stalks

local notation "St" => stalkComplex
local notation "λ₀" => stalkLocalization
local notation "L" => Scheme.Modules.pullback
local notation "U₀" => Scheme.Modules.pullbackPushforwardAdjunction

private def cochainUnit (a : X ⟶ Y) (M : Y.Modules) :
    (St Y.Modules).obj M ⟶ (C (P a)).obj ((St X.Modules).obj ((L a).obj M)) :=
  (St Y.Modules).map ((U₀ a).unit.app M) ≫ (mappedStalk (P a)).hom.app _

private lemma pullbackUnit_on_stalk (a : X ⟶ Y) (M : Y.Modules) :
    pullbackUnit a M ≫ (R a).map ((λ₀ X.Modules).hom.app ((L a).obj M)) =
      (λ₀ Y.Modules).hom.app M ≫ (Q).map (cochainUnit a M) ≫
        (η (P a)).app ((St X.Modules).obj ((L a).obj M)) := by
  simp only [pullbackUnit, unitOnStalk, NatTrans.comp_app, isoWhiskerLeft_hom, whiskerLeft_app,
    whiskerRight_app, associator_inv_app, associator_hom_app, Functor.comp_obj, id_comp, assoc]
  rw [← Functor.map_comp, Iso.inv_hom_id_app]
  erw [(R a).map_id, comp_id]
  erw [reassoc_of% ((λ₀ Y.Modules).hom.naturality ((U₀ a).unit.app M))]
  simp only [cochainUnit, Functor.map_comp, assoc]

set_option maxHeartbeats 1000000 in
private lemma cochainUnit_comp (a : X ⟶ Y) (b : Y ⟶ Z) (M : Z.Modules) :
    cochainUnit b M ≫ (C (P b)).map (cochainUnit a ((L b).obj M)) ≫
      (Scheme.Modules.pushforwardComp a b).hom.mapCochainComplexPlus.app _ ≫
      (C (P (a ≫ b))).map ((St X.Modules).map ((Scheme.Modules.pullbackComp a b).hom.app M)) =
    cochainUnit (a ≫ b) M := by
  simp only [cochainUnit, Functor.map_comp, assoc]
  have hn := (mappedStalk (P b)).hom.naturality ((U₀ a).unit.app ((L b).obj M))
  have hn' := ((mappedStalk (P (a ≫ b))).hom.naturality
    ((Scheme.Modules.pullbackComp a b).hom.app M)).symm
  let N := (L a).obj ((L b).obj M)
  change (St Z.Modules).map ((P b).map ((U₀ a).unit.app ((L b).obj M))) ≫ _ =
    _ ≫ (C (P b)).map ((St Y.Modules).map ((U₀ a).unit.app ((L b).obj M))) at hn
  change _ ≫ (C (P (a ≫ b))).map ((St X.Modules).map ((Scheme.Modules.pullbackComp a b).hom.app M)) =
    (St Z.Modules).map ((P (a ≫ b)).map ((Scheme.Modules.pullbackComp a b).hom.app M)) ≫ _ at hn'
  slice_lhs 2 3 => tactic => exact hn.symm
  slice_lhs 3 4 => tactic => exact mappedStalk_comp (P a) (P b) N
  slice_lhs 3 4 => tactic =>
    exact mappedStalk_natTrans (F := P a ⋙ P b) (G := P (a ≫ b))
      (Scheme.Modules.pushforwardComp a b).hom N
  slice_lhs 4 5 => tactic => exact hn'
  have hc := congrArg (fun v => (St Z.Modules).map v ≫
    (mappedStalk (P (a ≫ b))).hom.app ((L (a ≫ b)).obj M)) (ordinary_unit_comp a b M)
  simp only [(St Z.Modules).map_comp, assoc] at hc
  exact hc

@[reassoc]
private lemma merge_unit (a : X ⟶ Y) (b : Y ⟶ Z) (K : CochainComplex.Plus X.Modules) :
    (η (P b)).app ((C (P a)).obj K) ≫ (R b).map ((η (P a)).app K) ≫
      (mergePushforward a b).hom.app ((Q).obj K) =
    (Q).map ((Scheme.Modules.pushforwardComp a b).hom.mapCochainComplexPlus.app K) ≫
      (η (P (a ≫ b))).app K := by
  have h := composition_unit_on_complex (P a) (P b) K
  change _ ≫ (composePushforward a b).hom.app _ = _ at h
  erw [← reassoc_of% h]
  simp only [mergePushforward, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Iso.hom_inv_id_app_assoc, derivedIso, NatTrans.rightDerivedFunctorPlus_fac_app]

set_option maxHeartbeats 1000000 in
private lemma pullbackUnit_comp (a : X ⟶ Y) (b : Y ⟶ Z) (M : Z.Modules) :
    pullbackUnit b M ≫ (R b).map (pullbackUnit a ((L b).obj M)) ≫
      (mergePushforward a b).hom.app _ ≫
      (R (a ≫ b)).map ((S₀ X.Modules 0).map ((Scheme.Modules.pullbackComp a b).hom.app M)) =
    pullbackUnit (a ≫ b) M := by
  let N := (L b).obj M
  let J := (L a).obj N
  let J' := (L (a ≫ b)).obj M
  let t : J ⟶ J' := (Scheme.Modules.pullbackComp a b).hom.app M
  let l := (λ₀ X.Modules).hom.app J
  let l' := (λ₀ X.Modules).hom.app J'
  have hs := (λ₀ X.Modules).hom.naturality t
  change (S₀ X.Modules 0).map t ≫ l' = l ≫ (Q).map ((St X.Modules).map t) at hs
  have hmerge := (mergePushforward a b).hom.naturality l
  change (R b).map ((R a).map l) ≫ _ = _ ≫ (R (a ≫ b)).map l at hmerge
  have hb := pullbackUnit_on_stalk b M
  have ha := pullbackUnit_on_stalk a N
  have hcomp := pullbackUnit_on_stalk (a ≫ b) M
  have hn := (η (P b)).naturality (cochainUnit a N)
  change (Q).map ((C (P b)).map (cochainUnit a N)) ≫ _ = _ ≫
    (R b).map ((Q).map (cochainUnit a N)) at hn
  have ht := (η (P (a ≫ b))).naturality ((St X.Modules).map t)
  change (Q).map ((C (P (a ≫ b))).map ((St X.Modules).map t)) ≫ _ =
    _ ≫ (R (a ≫ b)).map ((Q).map ((St X.Modules).map t)) at ht
  have hi : IsIso ((R (a ≫ b)).map l') := by dsimp [l']; infer_instance
  apply (cancel_mono ((R (a ≫ b)).map l')).mp
  simp only [assoc]
  change pullbackUnit b M ≫ (R b).map (pullbackUnit a N) ≫
    (mergePushforward a b).hom.app _ ≫
    (R (a ≫ b)).map ((S₀ X.Modules 0).map t) ≫ (R (a ≫ b)).map l' = _
  rw [← (R (a ≫ b)).map_comp, hs, (R (a ≫ b)).map_comp, ← reassoc_of% hmerge,
    ← (R b).map_comp_assoc]
  erw [ha]
  simp only [(R b).map_comp, assoc]
  erw [reassoc_of% hb, ← reassoc_of% hn, merge_unit_assoc a b ((St X.Modules).obj J), ← ht, hcomp]
  have hc := congrArg (fun v => (λ₀ Z.Modules).hom.app M ≫ (Q).map v ≫
    (η (P (a ≫ b))).app ((St X.Modules).obj J')) (cochainUnit_comp a b M)
  simp only [(Q).map_comp, assoc] at hc
  exact hc

section Squares

variable {X' T T₂ : Scheme.{u}} {a : X' ⟶ X} {f : X ⟶ Z}
  {b : X' ⟶ T} {g : T ⟶ Z} {a₂ : W ⟶ X'} {b₂ : W ⟶ T₂} {g₂ : T₂ ⟶ T}

private def squareMap (h : a ≫ f = b ≫ g) : R a ⋙ R f ⟶ R b ⋙ R g :=
  (mergePushforward a f).hom ≫ (pushCongr h).hom ≫ (mergePushforward b g).inv

private lemma comparison_eq (h : a ≫ f = b ≫ g) (M : X.Modules) :
    derivedComparison h M = (R f).map (pullbackUnit a M) ≫ (squareMap h).app _ := by
  simp only [derivedComparison, pushforwardSquare, squareMap, pushCongr, mergePushforward,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, derivedIso,
    NatTrans.rightDerivedFunctorPlus_comp, NatTrans.comp_app, assoc]
  rfl

private theorem pastedEq (h : a ≫ f = b ≫ g) (h₂ : a₂ ≫ b = b₂ ≫ g₂) :
    (a₂ ≫ a) ≫ f = b₂ ≫ (g₂ ≫ g) :=
  (Category.assoc a₂ a f).trans ((congrArg (fun v => a₂ ≫ v) h).trans
    ((Category.assoc a₂ b g).symm.trans
      ((congrArg (fun v => v ≫ g) h₂).trans (Category.assoc b₂ g₂ g))))

set_option maxHeartbeats 1000000 in
@[reassoc]
private lemma squareMap_pasting (h : a ≫ f = b ≫ g) (h₂ : a₂ ≫ b = b₂ ≫ g₂)
    (K : DerivedCategory.Plus W.Modules) :
    (squareMap h).app ((R a₂).obj K) ≫ (R g).map ((squareMap h₂).app K) ≫
      (mergePushforward g₂ g).hom.app ((R b₂).obj K) =
    (R f).map ((mergePushforward a₂ a).hom.app K) ≫
      (squareMap (pastedEq h h₂)).app K := by
  apply (cancel_mono ((mergePushforward b₂ (g₂ ≫ g)).hom.app K)).mp
  simp only [squareMap, NatTrans.comp_app, assoc]
  erw [Iso.inv_hom_id_app, comp_id]
  rw [← merge_assoc b₂ g₂ g K]
  -- Expand the map of the inner square and cancel its inverse composition factor.
  simp only [(R g).map_comp, assoc]
  erw [← (R g).map_comp_assoc ((mergePushforward b₂ g₂).inv.app K)
    ((mergePushforward b₂ g₂).hom.app K), Iso.inv_hom_id_app, (R g).map_id, id_comp]
  rw [merge_congr_left_assoc, pushCongr_trans]
  let w : (a₂ ≫ b) ≫ g = b₂ ≫ (g₂ ≫ g) :=
    (congrArg (fun v => v ≫ g) h₂).trans (Category.assoc b₂ g₂ g)
  let w' : a₂ ≫ (b ≫ g) = b₂ ≫ (g₂ ≫ g) := (Category.assoc a₂ b g).symm.trans w
  have htail :
      (mergePushforward b g).inv.app ((R a₂).obj K) ≫
        (R g).map ((mergePushforward a₂ b).hom.app K) ≫
        (mergePushforward (a₂ ≫ b) g).hom.app K ≫ (pushCongr w).hom.app K =
      (mergePushforward a₂ (b ≫ g)).hom.app K ≫ (pushCongr w').hom.app K := by
    calc
      _ = (mergePushforward b g).inv.app ((R a₂).obj K) ≫
          (R g).map ((mergePushforward a₂ b).hom.app K) ≫
          (mergePushforward (a₂ ≫ b) g).hom.app K ≫
          (pushCongr (Category.assoc a₂ b g)).hom.app K ≫ (pushCongr w').hom.app K := by
        rw [pushCongr_trans (Category.assoc a₂ b g) w' K]
      _ = _ := by
        rw [merge_assoc_assoc a₂ b g K]
        exact Iso.inv_hom_id_app_assoc (mergePushforward b g) ((R a₂).obj K) _
  rw [htail, merge_congr_right_assoc a₂ h K]
  let e := (congrArg (fun v => a₂ ≫ v) h).trans w'
  rw [pushCongr_trans (congrArg (fun v => a₂ ≫ v) h) w' K, ← merge_assoc_assoc a₂ a f K]
  rw [pushCongr_trans (Category.assoc a₂ a f) e K]

set_option maxHeartbeats 1000000 in
/-- Canonical derived base change is compatible with pasting commutative squares. -/
theorem pastingCommutative (h : a ≫ f = b ≫ g) (h₂ : a₂ ≫ b = b₂ ≫ g₂)
    (w : (a₂ ≫ a) ≫ f = b₂ ≫ (g₂ ≫ g)) (M : X.Modules) :
    derivedComparison h M ≫
      (R g).map (derivedComparison h₂ ((L a).obj M)) ≫
      (mergePushforward g₂ g).hom.app _ ≫
      (R (g₂ ≫ g)).map ((R b₂).map ((S₀ W.Modules 0).map
        ((Scheme.Modules.pullbackComp a₂ a).hom.app M))) =
    derivedComparison w M := by
  have hw : w = pastedEq h h₂ := Subsingleton.elim _ _
  let v := pullbackUnit a₂ ((L a).obj M)
  let t := (S₀ W.Modules 0).map ((Scheme.Modules.pullbackComp a₂ a).hom.app M)
  have hn := (squareMap h).naturality v
  change (R f).map ((R a).map v) ≫ _ = _ ≫ (R g).map ((R b).map v) at hn
  have hn' := (squareMap w).naturality t
  change (R f).map ((R (a₂ ≫ a)).map t) ≫ _ = _ ≫ (R (g₂ ≫ g)).map ((R b₂).map t) at hn'
  simp only [comparison_eq, (R g).map_comp, assoc]
  erw [← reassoc_of% hn, squareMap_pasting_assoc h h₂, ← hw, ← hn']
  simp only [← (R f).map_comp_assoc]
  erw [pullbackUnit_comp a₂ a M]

end Squares

/-- The canonical base-change comparisons for composable Cartesian squares paste in
the bounded-below derived category before taking homology. -/
theorem pasting : pastingType.{u} := by
  intro X X' S T X₂ T₂ a f b g a₂ b₂ g₂ h h₂ M
  exact pastingCommutative h.w h₂.w (h₂.paste_horiz h).w M

end SchemeFoundations.DerivedBaseChangePasting

import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.AffineBaseChangeTensorSections
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineModuleOperations
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Representation.LinePushforwardProjection
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Scheme.Modules hiding pullback
open scoped AlgebraicGeometry TensorProduct

universe u

namespace SchemeFoundations.AffineBaseChangeTensorSections

noncomputable section

open Specs.SchemeFoundations.AffineModuleOperations (sectionsOn)
open Specs.SchemeFoundations.AffineBaseChangeTensorSections (baseSection)

open private chart_isPullback chartSectionsIso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineModuleOperations
open private affinePullbackSections from
  MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Representation.LinePushforwardProjection

private abbrev unit {X Y : Scheme.{u}} (p : Y ⟶ X) (F : X.Modules) :
    F ⟶ (pushforward p).obj ((Scheme.Modules.pullback p).obj F) :=
  (pullbackPushforwardAdjunction p).unit.app F

set_option backward.isDefEq.respectTransparency false in
theorem pullbackUnitCompApp :
    Specs.SchemeFoundations.AffineBaseChangeTensorSections.PullbackUnitCompApp.{u} := by
  intro X Y Z p q F U x
  have h := unit_conjugateEquiv
    ((pullbackPushforwardAdjunction p).comp (pullbackPushforwardAdjunction q))
    (pullbackPushforwardAdjunction (q ≫ p)) (pullbackComp q p).inv F
  rw [conjugateEquiv_pullbackComp_inv, Adjunction.comp_unit_app] at h
  have hcomp :
      (unit p F ≫ (pushforward p).map (unit q ((Scheme.Modules.pullback p).obj F))) ≫
        (pushforwardComp q p).hom.app _ ≫
        (pushforward (q ≫ p)).map ((pullbackComp q p).hom.app F) = unit (q ≫ p) F := by
    change (unit p F ≫ (pushforward p).map (unit q ((Scheme.Modules.pullback p).obj F))) ≫
        (pushforwardComp q p).hom.app _ =
      unit (q ≫ p) F ≫ (pushforward (q ≫ p)).map ((pullbackComp q p).inv.app F) at h
    rw [← Category.assoc, h, Category.assoc, ← Functor.map_comp,
      Iso.inv_hom_id_app, (pushforward (q ≫ p)).map_id]
    exact Category.comp_id _
  exact congrArg (fun k => k.app U x) hcomp

section Chart

variable {X Y : Scheme.{u}} {U : Y.Opens} (p : X ⟶ Y) [IsAffineHom p]
  (hU : IsAffineOpen U) (M : Y.Modules)

set_option quotPrecheck false in
local notation "V" => p ⁻¹ᵁ U
local notation "j" => hU.fromSpec
set_option quotPrecheck false in
local notation "i" => (hU.preimage p).fromSpec
local notation "g" => Spec.map (p.app U)

private def chartPushforwardComp :
    pushforward i ⋙ pushforward p ≅ pushforward g ⋙ pushforward j :=
  pushforwardComp i p ≪≫ pushforwardCongr (chart_isPullback p hU).w.symm ≪≫
    (pushforwardComp g j).symm

private def chartPullbackIso :
    (Scheme.Modules.pullback p ⋙ restrictFunctor i).obj M ≅
      (restrictFunctor j ⋙ Scheme.Modules.pullback g).obj M :=
  (((pullbackPushforwardAdjunction p).comp (restrictAdjunction i)).leftAdjointUniq
    (((restrictAdjunction j).comp (pullbackPushforwardAdjunction g)).ofNatIsoRight
      (chartPushforwardComp p hU).symm)).app M

set_option backward.isDefEq.respectTransparency false in
private lemma chartRestrictionUnit {T : Scheme.{u}} {W : T.Opens} (hW : IsAffineOpen W)
    (F : T.Modules) (s : ⊤ ⟶ hW.fromSpec ⁻¹ᵁ W) :
    ((restrictAdjunction hW.fromSpec).unit.app F).app W ≫ (F.restrict hW.fromSpec).presheaf.map s.op =
      (forget₂ (ModuleCat Γ(T, W)) Ab).map ((chartSectionsIso hW).inv.app F) := by
  let a := (chartSectionsIso hW).app F
  apply (cancel_mono ((forget₂ (ModuleCat Γ(T, W)) Ab).map a.hom)).mp
  change _ = (forget₂ (ModuleCat Γ(T, W)) Ab).map a.inv ≫
    (forget₂ (ModuleCat Γ(T, W)) Ab).map a.hom
  rw [← Functor.map_comp, Iso.inv_hom_id, (forget₂ (ModuleCat Γ(T, W)) Ab).map_id,
    Category.assoc]
  let t := hW.fromSpec
  let e : t ''ᵁ ⊤ = W := t.image_top_eq_opensRange.trans hW.opensRange_fromSpec
  change ((restrictAdjunction t).unit.app F).app W ≫
    (F.restrict t).presheaf.map s.op ≫
      (F.restrictAppIso t ⊤).hom ≫ F.presheaf.map (eqToHom e.symm).op = 𝟙 _
  rw [restrictAdjunction_unit_app_app]
  change F.presheaf.map (homOfLE (t.image_preimage_le W)).op ≫
    F.presheaf.map (t.opensFunctor.map s).op ≫
    F.presheaf.map (eqToHom e.symm).op = 𝟙 Γ(F, W)
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact (congrArg F.presheaf.map (Subsingleton.elim _ (𝟙 (op W)))).trans (F.presheaf.map_id _)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
private lemma chartPullbackUnit :
    (forget₂ (ModuleCat Γ(Y, U)) Ab).map ((chartSectionsIso hU).inv.app M) ≫
      (unit g (M.restrict j)).app ⊤ =
    (unit p M).app U ≫
      (forget₂ (ModuleCat Γ(X, V)) Ab).map
        ((chartSectionsIso (hU.preimage p)).inv.app ((Scheme.Modules.pullback p).obj M)) ≫
      (chartPullbackIso p hU M).hom.app ⊤ := by
  let L := (Scheme.Modules.pullback p).obj M
  let K := (Scheme.Modules.pullback g).obj (M.restrict j)
  let e := (chartPullbackIso p hU M).hom
  let b := unit g (M.restrict j)
  let r : ⊤ ⟶ i ⁻¹ᵁ V := homOfLE (hU.preimage p).fromSpec_preimage_self.ge
  let s : ⊤ ⟶ j ⁻¹ᵁ U := homOfLE hU.fromSpec_preimage_self.ge
  let adjL := (pullbackPushforwardAdjunction p).comp (restrictAdjunction i)
  let adjR := (restrictAdjunction j).comp (pullbackPushforwardAdjunction g)
  let E := chartPushforwardComp p hU
  have he := Adjunction.unit_leftAdjointUniq_hom_app adjL (adjR.ofNatIsoRight E.symm) M
  have heq : (unit p M ≫ (pushforward p).map ((restrictAdjunction i).unit.app L) ≫
        (pushforward i ⋙ pushforward p).map e) ≫ E.hom.app K =
      (restrictAdjunction j).unit.app M ≫ (pushforward j).map b := by
    simp only [Adjunction.ofNatIsoRight_unit, NatTrans.comp_app, Functor.whiskerLeft_app,
      Iso.symm_hom] at he
    change (unit p M ≫ (pushforward p).map ((restrictAdjunction i).unit.app L) ≫
        (pushforward i ⋙ pushforward p).map e) =
      ((restrictAdjunction j).unit.app M ≫ (pushforward j).map b) ≫ E.inv.app K at he
    rw [he, Category.assoc, Iso.inv_hom_id_app]
    exact Category.comp_id _
  have hh := congrArg (fun z => z.app U) heq
  simp only [Hom.comp_app, pushforward_map_app, Functor.comp_map] at hh
  have hr : (E.hom.app K).app U ≫ K.presheaf.map ((Opens.map (g).base).map s).op =
      K.presheaf.map r.op := by
    simp only [E, chartPushforwardComp, Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom,
      Hom.comp_app, pushforwardComp_hom_app_app, pushforwardCongr_hom_app_app,
      pushforwardComp_inv_app_app, Category.id_comp, Category.comp_id]
    rw [← Functor.map_comp, ← op_comp]
    congr 1
  have hh' := congrArg (fun z => z ≫ K.presheaf.map ((Opens.map (g).base).map s).op) hh
  simp only [Category.assoc, hr] at hh'
  have he' := (e.mapPresheaf.naturality r.op).symm
  change e.app (i ⁻¹ᵁ V) ≫ K.presheaf.map r.op =
      (L.restrict i).presheaf.map r.op ≫ e.app ⊤ at he'
  rw [he'] at hh'
  have hb := (b.mapPresheaf.naturality s.op).symm
  change b.app (j ⁻¹ᵁ U) ≫ K.presheaf.map ((Opens.map (g).base).map s).op =
    (M.restrict j).presheaf.map s.op ≫ b.app ⊤ at hb
  rw [hb, ← Category.assoc (((restrictAdjunction j).unit.app M).app U),
    chartRestrictionUnit] at hh'
  rw [← Category.assoc (((restrictAdjunction i).unit.app L).app V),
    chartRestrictionUnit] at hh'
  exact hh'.symm

set_option backward.isDefEq.respectTransparency false in
include hU in
private theorem chartSectionTensor (hM : M.IsQuasicoherent) :
    ∃ e : (sectionsOn X V).obj ((Scheme.Modules.pullback p).obj M) ≅
          (ModuleCat.extendScalars (p.app U).hom).obj ((sectionsOn Y U).obj M),
      ∀ s : Γ(M, U), e.hom (((pullbackPushforwardAdjunction p).unit.app M).app U s) =
        (ModuleCat.extendRestrictScalarsAdj (p.app U).hom).unit.app _ s := by
  let P := M.restrict j
  let L := (Scheme.Modules.pullback p).obj M
  let T := ModuleCat.extendScalars (p.app U).hom
  let a := (chartSectionsIso hU).app M
  let b := (chartSectionsIso (hU.preimage p)).app L
  let Q := chartPullbackIso p hU M
  let : M.IsQuasicoherent := hM
  let : IsIso P.fromTildeΓ := inferInstance
  obtain ⟨c, hc⟩ := affinePullbackSections (p.app U) P
  refine ⟨b.symm ≪≫ moduleSpecΓFunctor.mapIso Q ≪≫ c ≪≫ T.mapIso a, ?_⟩
  intro s
  have h := congrArg (fun d => d s) (chartPullbackUnit p hU M)
  change ((pullbackPushforwardAdjunction g).unit.app P).app ⊤ (a.inv s) =
    Q.hom.app ⊤ (b.inv (((pullbackPushforwardAdjunction p).unit.app M).app U s)) at h
  change (T.map a.hom) (c.hom (Q.hom.app ⊤
    (b.inv (((pullbackPushforwardAdjunction p).unit.app M).app U s)))) = _
  rw [← h]
  have h' := hc (a.inv s)
  change c.hom (((pullbackPushforwardAdjunction g).unit.app P).app ⊤ (a.inv s)) = _ at h'
  rw [h']
  have hn := congrArg (fun d => d (a.inv s))
    ((ModuleCat.extendRestrictScalarsAdj (p.app U).hom).unit.naturality a.hom)
  change (ModuleCat.extendRestrictScalarsAdj (p.app U).hom).unit.app _ (a.hom (a.inv s)) =
    (T.map a.hom) ((ModuleCat.extendRestrictScalarsAdj (p.app U).hom).unit.app _ (a.inv s)) at hn
  rw [Iso.inv_hom_id_apply] at hn
  exact hn.symm


end Chart

section

variable {A B : CommRingCat.{u}} {X Y : Scheme.{u}}
  {f : X ⟶ Spec A} {p : Y ⟶ X} {g : Y ⟶ Spec B} {φ : A ⟶ B}

set_option backward.isDefEq.respectTransparency false in
private lemma baseChangeChartPushout (h : IsPullback p g f (Spec.map φ))
    {U : X.Opens} (hU : IsAffineOpen U) :
    IsPushout (baseSection f U) φ (p.app U) (baseSection g (p ⁻¹ᵁ U)) := by
  let H := h
  let V := p ⁻¹ᵁ U
  have hV : V = p ⁻¹ᵁ U ⊓ g ⁻¹ᵁ (⊤ : (Spec B).Opens) := by simp [V]
  have hp := (isIso_pushoutSection_iff H le_top le_top hV).mp
    (isIso_pushoutSection_of_isAffineOpen H le_top le_top hV
      (isAffineOpen_top _) (isAffineOpen_top _) hU)
  apply hp.of_iso' (Scheme.ΓSpecIso A).symm (Iso.refl _) (Scheme.ΓSpecIso B).symm (Iso.refl _)
  · simp [baseSection]
  · simp only [Iso.symm_hom]
    have hh : (Spec.map φ).appLE ⊤ ⊤ le_top = (Spec.map φ).appTop := by
      exact (Scheme.Hom.appLE_eq_app (f := Spec.map φ) (U := ⊤))
    rw [hh, Scheme.ΓSpecIso_inv_naturality]
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    exact (Scheme.Hom.appLE_eq_app (f := p) (U := U))
  · simp only [Iso.symm_hom, Iso.refl_hom, Category.comp_id]
    rfl

end


section
variable {A B R S : CommRingCat.{u}} (a : A ⟶ R) (b : A ⟶ B)
  (c : R ⟶ S) (d : B ⟶ S) (h : IsPushout a b c d)
variable (M : ModuleCat.{u} R)

attribute [local instance] Algebra.TensorProduct.rightAlgebra

set_option backward.isDefEq.respectTransparency false in
include h in
private theorem tensorOfPushout :
    let : Algebra A R := a.hom.toAlgebra
    let : Algebra A B := b.hom.toAlgebra
    let : Algebra R S := c.hom.toAlgebra
    let : Module A M := Module.compHom M a.hom
    ∃ e : (S ⊗[R] M) ≃+ (B ⊗[A] M),
      ∀ (v : B) (m : M), e (d v ⊗ₜ[R] m) = v ⊗ₜ[A] m := by
  let : Algebra A R := a.hom.toAlgebra
  let : Algebra A B := b.hom.toAlgebra
  let : Algebra R S := c.hom.toAlgebra
  let : Module A M := Module.compHom M a.hom
  let : IsScalarTower A R M := IsScalarTower.of_compHom A R M
  let p := CommRingCat.isPushout_tensorProduct A R B
  let E : CommRingCat.of (R ⊗[A] B) ≅ S := p.isoIsPushout _ _ h
  have hl (r : R) : E.hom ((r : R) ⊗ₜ[A] (1 : B)) = c r :=
    congrArg (fun k : R ⟶ S => k r) (IsPushout.inl_isoIsPushout_hom _ _ p h)
  have hr (v : B) : E.inv (d v) = (1 : R) ⊗ₜ[A] v :=
    congrArg (fun k : B ⟶ CommRingCat.of (R ⊗[A] B) => k v) (IsPushout.inr_isoIsPushout_inv _ _ p h)
  let e₁ : (R ⊗[A] B) ≃ₗ[R] S :=
    { E.commRingCatIsoToRingEquiv.toAddEquiv with
      map_smul' := fun r x => by
        change E.hom (r • x) = r • E.hom x
        rw [Algebra.smul_def, Algebra.smul_def, map_mul]
        change E.hom (algebraMap R (R ⊗[A] B) r) * E.hom x = c r * E.hom x
        exact congrArg (fun z => z * E.hom x) (hl r) }
  let e := TensorProduct.congr e₁.symm (LinearEquiv.refl R M) ≪≫ₗ
    TensorProduct.comm R (R ⊗[A] B) M ≪≫ₗ
    TensorProduct.AlgebraTensorModule.cancelBaseChange A R R M B
  exact ⟨e.toAddEquiv.trans (TensorProduct.comm A M B).toAddEquiv, fun v m => by
    change (TensorProduct.comm A M B) (e (d v ⊗ₜ[R] m)) = _
    dsimp only [e, LinearEquiv.trans_apply]
    rw [TensorProduct.congr_tmul, TensorProduct.comm_tmul]
    change (TensorProduct.comm A M B)
      (TensorProduct.AlgebraTensorModule.cancelBaseChange A R R M B (m ⊗ₜ[R] E.inv (d v))) = _
    rw [hr, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, one_smul, TensorProduct.comm_tmul]⟩

end
set_option backward.isDefEq.respectTransparency false in
theorem baseChangeSections {A B : CommRingCat.{u}} {X Y : Scheme.{u}}
    {f : X ⟶ Spec A} {p : Y ⟶ X} {g : Y ⟶ Spec B} {φ : A ⟶ B}
    (h : IsPullback p g f (Spec.map φ)) [IsAffineHom p]
    {U : X.Opens} (hU : IsAffineOpen U) (F : X.Modules) (hF : F.IsQuasicoherent) :
    let N := (sectionsOn X U).obj F
    let : Module A N := Module.compHom N (baseSection f U).hom
    let : Algebra A B := φ.hom.toAlgebra
    ∃ e : Γ((Scheme.Modules.pullback p).obj F, p ⁻¹ᵁ U) ≃+ B ⊗[A] N,
      ∀ (b : B) (x : N),
      e (baseSection g (p ⁻¹ᵁ U) b •
        (show Γ((Scheme.Modules.pullback p).obj F, p ⁻¹ᵁ U) from
          ((pullbackPushforwardAdjunction p).unit.app F).app U x)) =
        b ⊗ₜ[A] x := by
  let N := (sectionsOn X U).obj F
  let V := p ⁻¹ᵁ U
  let : Module A N := Module.compHom N (baseSection f U).hom
  let : Algebra A B := φ.hom.toAlgebra
  let : Algebra Γ(X,U) Γ(Y,V) := (p.app U).hom.toAlgebra
  obtain ⟨e, he⟩ := chartSectionTensor p hU F hF
  obtain ⟨k, hk⟩ := tensorOfPushout (baseSection f U) φ (p.app U) (baseSection g V)
    (baseChangeChartPushout h hU) N
  refine ⟨e.toLinearEquiv.toAddEquiv.trans k, fun b x => ?_⟩
  let y : Γ((Scheme.Modules.pullback p).obj F, V) :=
    ((pullbackPushforwardAdjunction p).unit.app F).app U x
  change k (e.hom (baseSection g V b • y)) = _
  have hsmul := e.hom.hom.map_smul (baseSection g V b) y
  change e.hom (baseSection g V b • y) = baseSection g V b • e.hom y at hsmul
  rw [hsmul, show e.hom y = _ from he x]
  change k (baseSection g V b • ((1 : Γ(Y,V)) ⊗ₜ[Γ(X,U)] (x : N))) = _
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  exact hk b x

end

end SchemeFoundations.AffineBaseChangeTensorSections

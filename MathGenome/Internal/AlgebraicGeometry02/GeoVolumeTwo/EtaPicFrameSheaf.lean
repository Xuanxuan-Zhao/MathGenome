import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaPicFrameSheaf
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DesModules
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AmplePowerGlobalGeneration
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory Opposite
open SchemeFoundations.LineBundleSpecs
open SchemeFoundations.LineBundles (pullbackUnitIso pullbackIsLineBundle unitIsLineBundle)
open Scheme.Modules
universe u t
noncomputable section
namespace GeoVolumeTwo.EtaPicFrameSheaf
open DesModules DesModules.Glue DesModules.Affine
open private lineBundle_quasicoherent from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AmplePowerGlobalGeneration
open private unitHom_ext_top from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000
set_option maxRecDepth 2500
open private pullbackUnitIso_section from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
variable {X Y Z : Scheme.{u}}

lemma glueIso {ι : Type t} {T : ι → Scheme.{u}} (f : ∀ i, T i ⟶ X)
    (hf : Presieve.ofArrows T f ∈ Scheme.fpqcPrecoverage X)
    {M N : X.Modules} (hm : IsQuasicoherent M) (hn : IsQuasicoherent N)
    (e : ∀ i, (modulePullback (f i)).obj M ≅ (modulePullback (f i)).obj N)
    (he : Glue.Compatible f (fun i => (e i).hom)) :
    ∃ a : M ≅ N, ∀ i, (modulePullback (f i)).map a.hom = (e i).hom := by
  have hi : Glue.Compatible f (fun i => (e i).inv) := by
    intro i j W r s k hr hs
    let a := iter (f i) r k hr M ≪≫ (modulePullback r).mapIso (e i) ≪≫ (iter (f i) r k hr N).symm
    let b := iter (f j) s k hs M ≪≫ (modulePullback s).mapIso (e j) ≪≫ (iter (f j) s k hs N).symm
    have h : a = b := Iso.ext (he i j W r s k hr hs)
    simpa only [a,b,Iso.trans_inv,Iso.symm_inv,Functor.mapIso_inv,Category.assoc,along]
      using congrArg Iso.inv h
  obtain ⟨a,ha⟩ := compatible_full hf hm hn he
  obtain ⟨b,hb⟩ := compatible_full hf hn hm hi
  refine ⟨⟨a,b,?_,?_⟩,ha⟩
  · apply map_ext_fpqc f hf hm hm
    intro i
    rw [Functor.map_comp,ha,hb,Iso.hom_inv_id,(modulePullback (f i)).map_id]
  · apply map_ext_fpqc f hf hn hn
    intro i
    rw [Functor.map_comp,hb,ha,Iso.inv_hom_id,(modulePullback (f i)).map_id]

lemma one_pull (f : Y ⟶ X) :
    (pullbackUnitIso f).hom.app ⊤ (unitSection f (unit X) (1 : Γ(X,⊤))) =
      (1 : Γ(Y,⊤)) :=
  (pullbackUnitIso_section f ⊤ (1 : Γ(X,⊤))).trans (map_one (f.app ⊤).hom)

lemma pull_ext (f : Y ⟶ X) {M : Y.Modules}
    {a b : (modulePullback f).obj (unit X) ⟶ M}
    (h : a.app ⊤ (unitSection f (unit X) (1 : Γ(X,⊤))) =
         b.app ⊤ (unitSection f (unit X) (1 : Γ(X,⊤)))) : a = b := by
  apply (cancel_epi (pullbackUnitIso f).inv).mp
  apply unitHom_ext_top
  have t := congrArg ((pullbackUnitIso f).inv.app ⊤) (one_pull f)
  rw [← ConcreteCategory.comp_apply, ← Hom.comp_app, Iso.hom_inv_id, Hom.id_app,
    ConcreteCategory.id_apply] at t
  rw [Hom.comp_app, Hom.comp_app, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply, ← t]
  exact h

lemma step_eq (f : Y ⟶ X) (r : Z ⟶ Y) (k : Z ⟶ X) (hr : r ≫ f = k)
    (M : X.Modules) :
    (pullbackComp r f ≪≫ pullbackCongr hr).hom.app M = (iter f r k hr M).inv := by
  subst k
  simp only [Iso.trans_hom,pullbackCongr,eqToIso_refl,Iso.refl_hom,Category.comp_id]
  rfl

lemma coherence {S : Scheme.{u}} (p : X ⟶ S) (f : Y ⟶ X) (q : Y ⟶ S) (h : f ≫ p = q)
    (r : Z ⟶ Y) (k : Z ⟶ X) (l : Z ⟶ S) (hr : r ≫ f = k) (hl : r ≫ q = l)
    (M : S.Modules) :
    (iter q r l hl M).hom ≫ (modulePullback r).map (iter p f q h M).hom ≫
      (iter f r k hr ((modulePullback p).obj M)).inv =
    (iter p k l (by rw [← hr,Category.assoc,h,hl]) M).hom :=
  DesModulesLocal.iter_nat (F := Descent.modules) M p f q h r l k hl hr

variable {L : X.Modules} {U V W : X.Etale}
abbrev BasisAt (L : X.Modules) (U : X.Etale) :=
  unit U.left ≅ (modulePullback U.hom).obj L

def localIso (f : V ⟶ U) (a : BasisAt L V) :
    (modulePullback f.left).obj (unit U.left) ≅
    (modulePullback f.left).obj ((modulePullback U.hom).obj L) :=
  pullbackUnitIso f.left ≪≫ a ≪≫ iter U.hom f.left V.hom f.w L

lemma localIso_inj (f : V ⟶ U) {a b : BasisAt L V}
    (h : (localIso f a).hom = (localIso f b).hom) : a = b := by
  apply Iso.ext
  simp only [localIso,Iso.trans_hom,cancel_epi,cancel_mono] at h
  exact h

variable {F : X.Etaleᵒᵖ ⥤ Type u}
  (b : ∀ U : X.Etale, F.obj (op U) ≃ BasisAt L U)
  (hb : ∀ {W U : X.Etale} (f : W ⟶ U) (x : F.obj (op U)),
    (b W (F.map f.op x)).hom.app ⊤ (1 : Γ(W.left, ⊤)) =
    (iter U.hom f.left W.hom f.w L).inv.app ⊤
      (unitSection f.left _ ((b U x).hom.app ⊤ (1 : Γ(U.left, ⊤)))))

include hb in
lemma local_map (f : V ⟶ U) (x : F.obj (op U)) :
    (localIso f (b V (F.map f.op x))).hom = (modulePullback f.left).map (b U x).hom := by
  apply pull_ext
  rw [unit_natural]
  simp only [localIso,Iso.trans_hom,Hom.comp_app,ConcreteCategory.comp_apply,one_pull,hb]
  rw [← ConcreteCategory.comp_apply, ← Hom.comp_app, Iso.inv_hom_id, Hom.id_app,
    ConcreteCategory.id_apply]

include hb in
lemma along_local (f : V ⟶ U) (r : W ⟶ V) (k : W ⟶ U) (hr : r ≫ f = k)
    (x : F.obj (op V)) :
    along f.left (localIso f (b V x)).hom r.left k.left
      (show r.left ≫ f.left = k.left by subst k; rfl) =
      (localIso k (b W (F.map r.op x))).hom := by
  subst k
  apply pull_ext
  have c := coherence U.hom f.left V.hom f.w r.left (r ≫ f).left W.hom rfl r.w L
  have t := (Iso.inv_comp_eq _).mpr c.symm
  simp only [along,localIso,Iso.trans_hom,Functor.map_comp,Category.assoc]
  rw [← t]
  simp only [Hom.comp_app,ConcreteCategory.comp_apply,iter_unit,unit_natural,one_pull,hb]

section
open CategoryTheory.Limits
variable {ι : Type t} {T : ι → X.Etale} (f : ∀ i, T i ⟶ U)

lemma fpqc (h : Sieve.ofArrows T f ∈ X.smallEtaleTopology U) :
    Presieve.ofArrows (fun i => (T i).left) (fun i => (f i).left) ∈
      Scheme.fpqcPrecoverage U.left := by
  apply Scheme.proetalePrecoverage_le_fpqcPrecoverage
  apply Scheme.etalePrecoverage_le_proetalePrecoverage
  apply (Scheme.ofArrows_mem_precoverage_iff _).mpr
  refine ⟨fun x => Set.mem_iUnion.mp ?_, fun i => by infer_instance⟩
  rw [(Scheme.ofArrows_mem_smallEtaleTopology_iff f).mp h]
  trivial

include hb in
lemma compatible (x : ∀ i, F.obj (op (T i))) (hx : Presieve.Arrows.Compatible F f x) :
    Glue.Compatible (fun i => (f i).left)
      (fun i => (localIso (f i) (b _ (x i))).hom) := by
  intro i j Z r s k hr hs
  let p := pullback.fst (f i).left (f j).left
  let q := pullback.snd (f i).left (f j).left
  have hpq : p ≫ (f i).left = q ≫ (f j).left := pullback.condition
  let D : X.Etale := Scheme.Etale.mk (p ≫ (T i).hom)
  let a : D ⟶ T i := MorphismProperty.Over.homMk p rfl trivial
  let c : D ⟶ T j := MorphismProperty.Over.homMk q (by
    change q ≫ (T j).hom = p ≫ (T i).hom
    rw [← show (f i).left ≫ U.hom = (T i).hom from (f i).w, ← show (f j).left ≫ U.hom = (T j).hom from (f j).w, ← Category.assoc, ← Category.assoc, hpq]) trivial
  have eq : a ≫ f i = c ≫ f j := by
    apply (Scheme.Etale.forget X ⋙ Over.forget X).map_injective
    exact hpq
  have h := along_local b hb (f i) a (a ≫ f i) rfl (x i)
  rw [hx i j D a c eq] at h
  have hh := h.trans (along_local b hb (f j) c (a ≫ f i) eq.symm (x j)).symm
  let d := pullback.lift r s (hr.trans hs.symm)
  have dr : d ≫ a.left = r := pullback.lift_fst _ _ _
  have ds : d ≫ c.left = s := pullback.lift_snd _ _ _
  have dk : d ≫ (a ≫ f i).left = k := by
    change d ≫ a.left ≫ (f i).left = k
    rw [← Category.assoc,dr,hr]
  have H := congrArg (fun z => along (a ≫ f i).left z d k dk) hh
  rw [along_comp,along_comp] at H
  simp only [dr,ds] at H
  exact H
end

theorem descent : Specs.GeoVolumeTwo.EtaPicFrameSheaf.descent.{u} := by
  intro _ X L F b h
  have hb : ∀ {W U : X.Etale} (f : W ⟶ U) (x : F.obj (op U)),
      (b W (F.map f.op x)).hom.app ⊤ (1 : Γ(W.left, ⊤)) =
      (iter U.hom f.left W.hom f.w L.val).inv.app ⊤
        (unitSection f.left _ ((b U x).hom.app ⊤ (1 : Γ(U.left, ⊤)))) := by
    intro W U f x
    rw [← step_eq]
    exact h f x
  rw [isSheaf_iff_isSheaf_of_type]
  intro U S hS
  obtain ⟨ι,T,f,rfl⟩ := S.exists_eq_ofArrows
  apply (Presieve.isSheafFor_iff_generate _).mp
  apply (Presieve.isSheafFor_arrows_iff F f).mpr
  intro x hx
  have hm := lineBundle_quasicoherent (unitIsLineBundle U.left)
  have hn := lineBundle_quasicoherent (pullbackIsLineBundle U.hom L.val L.property)
  obtain ⟨e,he⟩ := glueIso _ (fpqc f hS) hm hn
    (fun i => localIso (f i) (b _ (x i))) (compatible b hb f x hx)
  refine ⟨(b U).symm e, fun i => ?_, fun y hy => ?_⟩
  · apply (b _).injective
    apply localIso_inj (f i)
    rw [local_map b hb, Equiv.apply_symm_apply, he]
  · apply (b U).injective
    rw [Equiv.apply_symm_apply]
    apply Iso.ext
    apply map_ext_fpqc _ (fpqc f hS) hm hn
    intro i
    rw [← local_map b hb (f i), hy, he]

end GeoVolumeTwo.EtaPicFrameSheaf

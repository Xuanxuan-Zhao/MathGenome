import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CartierSquareZeroChartTransport
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

noncomputable section

universe u

namespace SchemeFoundations.CartierSquareZeroChartTransport

open LineBundleSpecs (unit)
open Specs.SchemeFoundations.CartierSquareZeroChartTransport
open Specs.SchemeFoundations.ExceptionalPointConormal (pullSection)
open Specs.SchemeFoundations.NilpotentCartierThickeningLayers

section LayerTransport
variable {X W : Scheme.{u}} (a : W ⟶ X) (I : X.IdealSheafData)

private abbrev layerBase (n : ℕ) := thickeningι (I.comap a) n ≫ a

private theorem layerBase_transition :
    firstInclusion (I.comap a) 1 ≫ layerBase a I 2 = layerBase a I 1 := by
  rw [layerBase, ← Category.assoc, thickeningTransition_comp_ι]

private theorem layerBase_app_zero (U : X.Opens) (r : Γ(X, U))
    (h : I.subschemeι.app U r = 0) : (layerBase a I 1).app U r = 0 := by
  have hk : I.subschemeι.ker ≤ (layerBase a I 1).ker := by
    rw [layerBase, Scheme.Hom.ker_comp]
    change I.subschemeι.ker ≤ (((I.comap a) ^ (1 : ℕ)).subschemeι.ker.map a)
    rw [Scheme.IdealSheafData.ker_subschemeι, Scheme.IdealSheafData.ker_subschemeι, pow_one]
    exact Scheme.IdealSheafData.le_map_comap I a
  let j := IsClosedImmersion.lift I.subschemeι (layerBase a I 1) hk
  have hcomp : j ≫ I.subschemeι = layerBase a I 1 := IsClosedImmersion.lift_fac _ _ _
  rw [← hcomp]
  change j.app _ (I.subschemeι.app U r) = 0
  rw [h, map_zero]

private def unitToSecondLayer {A : X.Modules} (v : A ⟶ unit X) :
    A ⟶ (Scheme.Modules.pushforward (layerBase a I 2)).obj (unit _) :=
  v ≫ SheafOfModules.unitToPushforwardObjUnit (layerBase a I 2).toRingCatSheafHom

private theorem app_zero_of_eq {X T : Scheme.{u}} {f g : T ⟶ X} (eq : f = g)
    {U : X.Opens} {r : Γ(X, U)} (h : f.app U r = 0) : g.app U r = 0 := by
  subst g
  exact h

private theorem unitPushforward_condition {X T S : Scheme.{u}} (c : T ⟶ X) (t : S ⟶ T)
    {A : X.Modules} (v : A ⟶ unit X)
    (h : ∀ U s, (t ≫ c).app U (v.app U s) = 0) :
    (v ≫ SheafOfModules.unitToPushforwardObjUnit c.toRingCatSheafHom) ≫
      (Scheme.Modules.pushforward c).map
        (SheafOfModules.unitToPushforwardObjUnit t.toRingCatSheafHom) = 0 := by
  apply Scheme.Modules.hom_ext
  intro U
  ext s
  exact h U s

private theorem unitToSecondLayer_condition {A : X.Modules} (v : A ⟶ unit X)
    (hv : ∀ U s, I.subschemeι.app U (v.app U s) = 0) :
    unitToSecondLayer a I v ≫ (Scheme.Modules.pushforward (layerBase a I 2)).map
      (thickeningLayerMap (I.comap a) 1) = 0 :=
  unitPushforward_condition (layerBase a I 2) (firstInclusion (I.comap a) 1) v
    (fun U s ↦ app_zero_of_eq (layerBase_transition a I).symm
      (layerBase_app_zero a I U (v.app U s) (hv U s)))

private def liftToMapKernel {T S : Scheme.{u}} (c : T ⟶ S)
    {A : S.Modules} {M N : T.Modules} (d : M ⟶ N)
    (v : A ⟶ (Scheme.Modules.pushforward c).obj M)
    (hv : v ≫ (Scheme.Modules.pushforward c).map d = 0) :
    A ⟶ (Scheme.Modules.pushforward c).obj (kernel d) :=
  let F := Scheme.Modules.pushforward c
  letI : F.Additive := inferInstanceAs ((Scheme.Modules.pushforward c).Additive)
  letI : PreservesLimits F := (Scheme.Modules.pullbackPushforwardAdjunction c).rightAdjoint_preservesLimits
  kernel.lift _ v hv ≫ (PreservesKernel.iso F d).inv

private theorem liftToMapKernel_inclusion {T S : Scheme.{u}} (c : T ⟶ S)
    {A : S.Modules} {M N : T.Modules} (d : M ⟶ N)
    (v : A ⟶ (Scheme.Modules.pushforward c).obj M)
    (hv : v ≫ (Scheme.Modules.pushforward c).map d = 0) :
    liftToMapKernel c d v hv ≫ (Scheme.Modules.pushforward c).map (kernel.ι d) = v := by
  unfold liftToMapKernel
  dsimp only
  rw [Category.assoc, PreservesKernel.iso_inv_ι, kernel.lift_ι]

private def unitToLayer {A : X.Modules} (v : A ⟶ unit X)
    (hv : ∀ U s, I.subschemeι.app U (v.app U s) = 0) :
    A ⟶ (Scheme.Modules.pushforward (layerBase a I 2)).obj (thickeningLayer (I.comap a) 1) :=
  liftToMapKernel (layerBase a I 2) (thickeningLayerMap (I.comap a) 1)
    (unitToSecondLayer a I v) (unitToSecondLayer_condition a I v hv)

private def layerPushforwardIso (L : (thickening (I.comap a) 1).Modules) :
    (Scheme.Modules.pushforward (layerBase a I 2)).obj (firstPush (I.comap a) 1 L) ≅
      (Scheme.Modules.pushforward (layerBase a I 1)).obj L :=
  ((Scheme.Modules.pushforwardComp (firstInclusion (I.comap a) 1) (layerBase a I 2)) ≪≫
    Scheme.Modules.pushforwardCongr (layerBase_transition a I)).app L

private def mapToConormal {A : X.Modules} (v : A ⟶ unit X)
    (hv : ∀ U s, I.subschemeι.app U (v.app U s) = 0)
    {L : (thickening (I.comap a) 1).Modules} (e : LayerComparison (I.comap a) 1 L) :
    (Scheme.Modules.pullback (layerBase a I 1)).obj A ⟶ L :=
  ((Scheme.Modules.pullbackPushforwardAdjunction (layerBase a I 1)).homEquiv _ _).symm
    (unitToLayer a I v hv ≫
      (Scheme.Modules.pushforward (layerBase a I 2)).map e.inv ≫ (layerPushforwardIso a I L).hom)

private theorem conormal_adjoint_condition {A : X.Modules} (v : A ⟶ unit X)
    (hv : ∀ U s, I.subschemeι.app U (v.app U s) = 0)
    {L : (thickening (I.comap a) 1).Modules} (e : LayerComparison (I.comap a) 1 L) :
    ((Scheme.Modules.pullbackPushforwardAdjunction (layerBase a I 1)).homEquiv _ _
      (mapToConormal a I v hv e)) ≫ (layerPushforwardIso a I L).inv ≫
      (Scheme.Modules.pushforward (layerBase a I 2)).map (e.hom ≫ layerInclusion (I.comap a) 1) =
        unitToSecondLayer a I v := by
  unfold mapToConormal
  rw [Equiv.apply_symm_apply]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  let F := Scheme.Modules.pushforward (layerBase a I 2)
  have h : F.map e.inv ≫ F.map (e.hom ≫ layerInclusion (I.comap a) 1) =
      F.map (layerInclusion (I.comap a) 1) :=
    (F.map_comp _ _).symm.trans (congrArg F.map (e.inv_hom_id_assoc _))
  rw [h]
  exact liftToMapKernel_inclusion _ _ _ _

end LayerTransport

private theorem pushforward_composition_inv_app {S T X : Scheme.{u}} {t : S ⟶ T}
    {c : T ⟶ X} {b : S ⟶ X} (h : t ≫ c = b) (L : S.Modules) (U : X.Opens)
    (s : Γ(L, b ⁻¹ᵁ U)) :
    (((Scheme.Modules.pushforwardComp t c ≪≫ Scheme.Modules.pushforwardCongr h).app L).inv).app U s =
      L.presheaf.map (eqToHom (show t ⁻¹ᵁ (c ⁻¹ᵁ U) = b ⁻¹ᵁ U by subst b; rfl)).op s := by
  subst b
  rfl

private theorem restrict_twice_eq {T : Scheme.{u}} (L : T.Modules)
    {U A B V : T.Opens} (f : A ⟶ U) (g : V ⟶ A) (h : B ⟶ U) (i : V ⟶ B) (s : Γ(L, U)) :
    L.presheaf.map g.op (L.presheaf.map f.op s) =
      L.presheaf.map i.op (L.presheaf.map h.op s) := by
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    ← Functor.map_comp, ← Functor.map_comp]
  rfl

/-- Regard a section on the inverse image as a section of the direct image. -/
private def pushforwardSection {S T : Scheme.{u}} (t : S ⟶ T) (L : S.Modules)
    (V : T.Opens) (s : Γ(L, t ⁻¹ᵁ V)) : Γ((Scheme.Modules.pushforward t).obj L, V) :=
  cast (congrArg (fun C : AddCommGrpCat.{u} ↦ (C : Type u))
    (Scheme.Modules.pushforward_obj_obj t L V).symm) s

private theorem restrict_preimage_comp {S T W X : Scheme.{u}} {t : S ⟶ T}
    {c : T ⟶ X} {b : S ⟶ X} (e : t ≫ c = b) {j₁ : S ⟶ W} {j₂ : T ⟶ W}
    (L : S.Modules) (U : X.Opens) (V : W.Opens)
    (d : t ⁻¹ᵁ (j₂ ⁻¹ᵁ V) = j₁ ⁻¹ᵁ V) (s : Γ(L, b ⁻¹ᵁ U))
    (h₁ : j₁ ⁻¹ᵁ V ≤ b ⁻¹ᵁ U) (h₂ : j₂ ⁻¹ᵁ V ≤ c ⁻¹ᵁ U) :
    pushforwardSection t L (j₂ ⁻¹ᵁ V)
      (L.presheaf.map (eqToHom d).op (L.presheaf.map (homOfLE h₁).op s)) =
      ((Scheme.Modules.pushforward t).obj L).presheaf.map (homOfLE h₂).op
        (((Scheme.Modules.pushforwardComp t c ≪≫ Scheme.Modules.pushforwardCongr e).app L).inv.app U s) := by
  change L.presheaf.map (eqToHom d).op (L.presheaf.map (homOfLE h₁).op s) = _
  rw [pushforward_composition_inv_app e L U s, Scheme.Modules.pushforward_obj_presheaf_map]
  apply restrict_twice_eq

set_option backward.isDefEq.respectTransparency false in
private theorem restrict_chart_value {S T W X : Scheme.{u}} {t : S ⟶ T}
    (j₁ : S ⟶ W) (j₂ : T ⟶ W) (a : W ⟶ X)
    (e : t ≫ (j₂ ≫ a) = j₁ ≫ a)
    {L : S.Modules} (g : (Scheme.Modules.pushforward t).obj L ⟶ unit T)
    (U : X.Opens) (V : W.Opens) (h : V ≤ a ⁻¹ᵁ U)
    (d : t ⁻¹ᵁ (j₂ ⁻¹ᵁ V) = j₁ ⁻¹ᵁ V) (s : Γ(L, (j₁ ≫ a) ⁻¹ᵁ U)) (r : Γ(X, U))
    (hw : g.app ((j₂ ≫ a) ⁻¹ᵁ U)
      (((Scheme.Modules.pushforwardComp t (j₂ ≫ a) ≪≫ Scheme.Modules.pushforwardCongr e).app L).inv.app U s) =
        (j₂ ≫ a).app U r) :
    let h₁ : j₁ ⁻¹ᵁ V ≤ (j₁ ≫ a) ⁻¹ᵁ U := j₁.preimage_mono h
    g.app (j₂ ⁻¹ᵁ V) (pushforwardSection t L (j₂ ⁻¹ᵁ V)
      (L.presheaf.map (eqToHom d).op (L.presheaf.map (homOfLE h₁).op s))) =
      j₂.app V (a.appLE U V h r) := by
  dsimp only
  let c := j₂ ≫ a
  let h₁ : j₁ ⁻¹ᵁ V ≤ (j₁ ≫ a) ⁻¹ᵁ U := j₁.preimage_mono h
  let h₂ : j₂ ⁻¹ᵁ V ≤ c ⁻¹ᵁ U := j₂.preimage_mono h
  let w : Γ((Scheme.Modules.pushforward t).obj L, c ⁻¹ᵁ U) :=
    ((Scheme.Modules.pushforwardComp t c ≪≫ Scheme.Modules.pushforwardCongr e).app L).inv.app U s
  have hs := restrict_preimage_comp e L U V d s h₁ h₂
  change pushforwardSection t L (j₂ ⁻¹ᵁ V)
      (L.presheaf.map (eqToHom d).op (L.presheaf.map (homOfLE h₁).op s)) =
    ((Scheme.Modules.pushforward t).obj L).presheaf.map (homOfLE h₂).op w at hs
  have hg := PresheafOfModules.naturality_apply g.val (homOfLE h₂).op w
  have hc : c.appLE U (j₂ ⁻¹ᵁ V) h₂ r = j₂.app V (a.appLE U V h r) := by
    have hcomp := Scheme.Hom.appLE_comp_appLE j₂ a U V (j₂ ⁻¹ᵁ V) h le_rfl
    rw [j₂.appLE_eq_app] at hcomp
    exact (congrArg (fun m : Γ(X, U) ⟶ Γ(T, j₂ ⁻¹ᵁ V) ↦ m r) hcomp).symm
  calc
    _ = g.app (j₂ ⁻¹ᵁ V) (((Scheme.Modules.pushforward t).obj L).presheaf.map (homOfLE h₂).op w) :=
      congrArg (g.app (j₂ ⁻¹ᵁ V)) hs
    _ = T.presheaf.map (homOfLE h₂).op (g.app (c ⁻¹ᵁ U) w) := hg
    _ = c.appLE U (j₂ ⁻¹ᵁ V) h₂ r := congrArg (T.presheaf.map (homOfLE h₂).op) hw
    _ = _ := hc

/-- Evaluate the adjoint factorization on sections before restriction. -/
private theorem adjoint_factorization_app {S T X : Scheme.{u}} {b : S ⟶ X}
    {c : T ⟶ X} {t : S ⟶ T} {A : X.Modules} {L : S.Modules}
    (f : (Scheme.Modules.pullback b).obj A ⟶ L)
    (E : (Scheme.Modules.pushforward c).obj ((Scheme.Modules.pushforward t).obj L) ≅
      (Scheme.Modules.pushforward b).obj L)
    (g : (Scheme.Modules.pushforward t).obj L ⟶ unit T) (v : A ⟶ unit X)
    (eq : ((Scheme.Modules.pullbackPushforwardAdjunction b).homEquiv _ _ f) ≫ E.inv ≫
      (Scheme.Modules.pushforward c).map g =
      v ≫ SheafOfModules.unitToPushforwardObjUnit c.toRingCatSheafHom)
    (U : X.Opens) (s : Γ(A, U)) :
    g.app (c ⁻¹ᵁ U) (E.inv.app U (pullSection f s)) = c.app U (v.app U s) := by
  exact congrArg (fun m ↦ m.app U s) eq

private theorem layerChartValue_eq {W : Scheme.{u}} (J : W.IdealSheafData)
    {L : (thickening J 1).Modules} (e : LayerComparison J 1 L) (V : W.Opens)
    (s : Γ(L, (thickeningι J 1) ⁻¹ᵁ V)) :
    layerChartValue J e V s =
      (e.hom ≫ layerInclusion J 1).app ((thickeningι J 2) ⁻¹ᵁ V)
        (pushforwardSection (firstInclusion J 1) L ((thickeningι J 2) ⁻¹ᵁ V)
          (L.presheaf.map (eqToHom (thickeningTransition_preimage J
            (Nat.succ_le_succ (Nat.zero_le 1)) V)).op s)) := by
  unfold layerChartValue pushChartSection pushforwardSection
  rfl

set_option maxHeartbeats 500000 in
private theorem chart_of_adjoint_factorization {S T W X : Scheme.{u}}
    (t : S ⟶ T) (j₁ : S ⟶ W) (j₂ : T ⟶ W) (a : W ⟶ X)
    (ht : t ≫ (j₂ ≫ a) = j₁ ≫ a)
    (preimageEq : ∀ V : W.Opens, t ⁻¹ᵁ (j₂ ⁻¹ᵁ V) = j₁ ⁻¹ᵁ V)
    {A : X.Modules} {L : S.Modules} (v : A ⟶ unit X)
    (f : (Scheme.Modules.pullback (j₁ ≫ a)).obj A ⟶ L)
    (g : (Scheme.Modules.pushforward t).obj L ⟶ unit T)
    (hg : ((Scheme.Modules.pullbackPushforwardAdjunction (j₁ ≫ a)).homEquiv _ _ f) ≫
      ((Scheme.Modules.pushforwardComp t (j₂ ≫ a) ≪≫ Scheme.Modules.pushforwardCongr ht).app L).inv ≫
      (Scheme.Modules.pushforward (j₂ ≫ a)).map g =
      v ≫ SheafOfModules.unitToPushforwardObjUnit (j₂ ≫ a).toRingCatSheafHom)
    (chart : ∀ V : W.Opens, Γ(L, j₁ ⁻¹ᵁ V) → Γ(T, j₂ ⁻¹ᵁ V))
    (hchart : ∀ (V : W.Opens) (s : Γ(L, j₁ ⁻¹ᵁ V)),
      chart V s = g.app (j₂ ⁻¹ᵁ V) (pushforwardSection t L (j₂ ⁻¹ᵁ V)
        (L.presheaf.map (eqToHom (preimageEq V)).op s))) :
    ∀ (U : X.Opens) (V : W.Opens) (h : V ≤ a ⁻¹ᵁ U) (s : Γ(A, U)),
      let h₁ : j₁ ⁻¹ᵁ V ≤ (j₁ ≫ a) ⁻¹ᵁ U := j₁.preimage_mono h
      chart V (L.presheaf.map (homOfLE h₁).op (pullSection f s)) =
        j₂.app V (a.appLE U V h (v.app U s)) := by
  intro U V h s
  dsimp only
  let E := (Scheme.Modules.pushforwardComp t (j₂ ≫ a) ≪≫ Scheme.Modules.pushforwardCongr ht).app L
  let q := pullSection f s
  let h₁ : j₁ ⁻¹ᵁ V ≤ (j₁ ≫ a) ⁻¹ᵁ U := j₁.preimage_mono h
  have hq := @adjoint_factorization_app S T X (j₁ ≫ a) (j₂ ≫ a) t A L f E g v hg U s
  exact (hchart V (L.presheaf.map (homOfLE h₁).op q)).trans
    (@restrict_chart_value S T W X t j₁ j₂ a ht L g U V h (preimageEq V) q (v.app U s) hq)

/-- Pull back sections vanishing on the closed subscheme and take their classes
in the kernel layer of the second thickening. -/
theorem mapToConormal_with_chart : mapToConormal_with_chartType.{u} := by
  intro X W a I A v hv L e
  let J := I.comap a
  let j₁ := thickeningι J 1
  let j₂ := thickeningι J 2
  let t := firstInclusion J 1
  let f := mapToConormal a I v hv e
  refine ⟨f, ?_⟩
  exact @chart_of_adjoint_factorization
    (thickening J 1) (thickening J 2) W X t j₁ j₂ a
    (layerBase_transition a I)
    (thickeningTransition_preimage J (Nat.succ_le_succ (Nat.zero_le 1)))
    A L v f (e.hom ≫ layerInclusion J 1)
    (conormal_adjoint_condition a I v hv e)
    (layerChartValue J e) (layerChartValue_eq J e)

end SchemeFoundations.CartierSquareZeroChartTransport

import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ChowFirstChernAction
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.NormalLocalTameReciprocity
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowTameStalkComparison
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierRestrictionOfCycles
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperPushforwardOnChow
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FlatPullbackOnChow
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.NormalLocalTameReciprocity
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

universe u

open private isIso_sectionMap_iff frameStalkEquiv germ_restrict germ_smul germ_map stalkMap tensor_frame tensorSection_smul
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private pullbackSection_res pullback_frame from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierAndWeilDivisors
open private pointDim_closedImmersion from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowCycleGroups
open private order_eq_of_equationClass
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierRestrictionOfCycles
open private reducedClosure_genericImage order_pullback_zero_over_generic
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FlatPullbackPrincipalDescent
open private pointDim_generic pointDim_map_le pointDim_lt_of_ne_generic
  map_apply_eq_finsum map_eq_zero_of_pointDim weil_support_dim
  integral_image properPush_single properPush_cutWeil properPush_congr
  principalImage_eq_properPush residueDegree_preimmersion from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperPushforwardOnChow
open private ord_pow residueDegree_comp from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PrincipalDivisorsOnProperIntegralCurves

namespace SchemeFoundations.ChowFirstChernAction

open _root_.Specs.SchemeFoundations.ChowFirstChernAction
open SchemeFoundations.LineBundleSpecs (LineBundle Section sectionMap germ tensor)
open SchemeFoundations.LineBundles (restrictSection tensorSection pullbackSection)
open SchemeFoundations.ChowCycleSpecs
open SchemeFoundations.DivisorSpecs
open _root_.SchemeFoundations.Specs.IntegralCurves (genericStalkMap)

noncomputable section

set_option linter.style.haveILetI false

variable {X : Scheme.{u}}

private theorem pointDim_closed {V W : Scheme.{u}} (i : V ⟶ W) [IsClosedImmersion i] (x : V) :
    pointDim (i x) = pointDim x :=
  pointDim_closedImmersion i x

private theorem existsFrame (L : LineBundle X) (x : X) :
    ∃ (U : X.Opens) (_ : x ∈ U) (t : Section L.val U), IsIso (sectionMap t) := by
  obtain ⟨U, hx, ⟨e⟩⟩ := L.property x
  refine ⟨U, hx, (LineBundles.sectionEquiv L.val U).symm e.inv, ?_⟩
  change IsIso ((LineBundles.sectionEquiv L.val U) ((LineBundles.sectionEquiv L.val U).symm e.inv))
  rw [Equiv.apply_symm_apply]
  infer_instance

private theorem generic_mem [IsIntegral X] {U : X.Opens} {x : X} (hx : x ∈ U) :
    genericPoint X ∈ U :=
  (genericPoint_spec X).mem_open_set_iff U.isOpen |>.mpr ⟨x, trivial, hx⟩

theorem rationalSectionExists_conditional : rationalSectionExistsType.{u} := by
  intro X _ L
  obtain ⟨U, hη, t, ht⟩ := existsFrame L (genericPoint X)
  let e := frameStalkEquiv t ht (genericPoint X) hη
  exact ⟨⟨e 1, fun h ↦ one_ne_zero (e.injective (h.trans e.map_zero.symm))⟩⟩

section Integral

variable [IsIntegral X] {M : X.Modules}

omit [IsIntegral X] in
/-- Express one frame in another over their common open by a unit. -/
private theorem frameTransition {U V W : X.Opens} (hWU : W ≤ U) (hWV : W ≤ V)
    (t : Section M U) (v : Section M V) (ht : IsIso (sectionMap t))
    (hv : IsIso (sectionMap v)) :
    ∃ c : Γ(X, W)ˣ, restrictSection (homOfLE hWV) v =
      (c : Γ(X, W)) • restrictSection (homOfLE hWU) t := by
  let t' := restrictSection (homOfLE hWU) t
  let v' := restrictSection (homOfLE hWV) v
  have htb := (isIso_sectionMap_iff t).mp ht W hWU
  have hvb := (isIso_sectionMap_iff v).mp hv W hWV
  obtain ⟨c, hc : c • t' = v'⟩ := htb.surjective v'
  obtain ⟨d, hd : d • v' = t'⟩ := hvb.surjective t'
  have hdc : d * c = 1 := htb.injective (by
    change (d * c) • t' = (1 : Γ(X, W)) • t'
    rw [mul_smul, hc, hd, one_smul])
  exact ⟨⟨c, d, by rwa [mul_comm], hdc⟩, hc.symm⟩

private theorem frameEquationClass_eq {U V : X.Opens} {x : X} (hx : x ∈ U) (hx' : x ∈ V)
    (hη : genericPoint X ∈ U) (hη' : genericPoint X ∈ V)
    (t : Section M U) (v : Section M V) (ht : IsIso (sectionMap t)) (hv : IsIso (sectionMap v))
    (a b : X.functionFieldˣ)
    (h : (a : X.functionField) • germ (genericPoint X) hη t =
      (b : X.functionField) • germ (genericPoint X) hη' v) :
    equationClass x a = equationClass x b := by
  let W := U ⊓ V
  have hxW : x ∈ W := ⟨hx, hx'⟩
  have hηW : genericPoint X ∈ W := ⟨hη, hη'⟩
  let : Nonempty W := ⟨⟨x, hxW⟩⟩
  obtain ⟨c, hc⟩ := frameTransition (W := W) inf_le_left inf_le_right t v ht hv
  let f := Units.map (X.germToFunctionField W).hom.toMonoidHom c
  have hf : f ∈ localUnits X x := by
    refine ⟨Units.map (X.presheaf.germ W x hxW).hom.toMonoidHom c, Units.ext ?_⟩
    exact X.algebraMap_germ_eq_germToFunctionField hxW (c : Γ(X, W))
  have hvg : germ (genericPoint X) hη' v =
      (f : X.functionField) • germ (genericPoint X) hη t := by
    calc
      germ (genericPoint X) hη' v =
          germ (genericPoint X) hηW (restrictSection (homOfLE inf_le_right) v) :=
        (germ_restrict v (homOfLE inf_le_right) (genericPoint X) hηW).symm
      _ = germ (genericPoint X) hηW
            ((c : Γ(X, W)) • restrictSection (homOfLE inf_le_left) t) :=
        congrArg (germ (genericPoint X) hηW) hc
      _ = _ := (germ_smul _ _ _ _).trans <|
        congrArg (fun m ↦ (f : X.functionField) • m)
          (germ_restrict t (homOfLE inf_le_left) (genericPoint X) hηW)
  rw [hvg, ← mul_smul] at h
  have hab : a = b * f := Units.ext ((frameStalkEquiv t ht (genericPoint X) hη).injective h)
  have hf' : equationClass x f = 1 := (QuotientGroup.eq_one_iff f).mpr hf
  rw [hab, map_mul, hf']
  exact @mul_one (CartierFiber X x) _ (equationClass x b)

private theorem existsFrameEquation (L : LineBundle X) (s : RationalSection L.val) (x : X) :
    ∃ (U : X.Opens) (_ : x ∈ U) (hη : genericPoint X ∈ U)
      (t : Section L.val U) (_ : IsIso (sectionMap t)) (a : X.functionFieldˣ),
      s.val = (a : X.functionField) • germ (genericPoint X) hη t := by
  obtain ⟨U, hx, t, ht⟩ := existsFrame L x
  let hη := generic_mem hx
  obtain ⟨a, ha⟩ := (frameStalkEquiv t ht (genericPoint X) hη).surjective s.val
  have han : a ≠ 0 := fun h ↦ s.property (ha.symm.trans (h ▸ LinearEquiv.map_zero _))
  exact ⟨U, hx, hη, t, ht, Units.mk0 a han, ha.symm⟩

private theorem sectionDivisors_eq {s : RationalSection M} {D E : CartierDiv X}
    (hD : IsSectionDivisor s D) (hE : IsSectionDivisor s E) : D = E := by
  apply Subtype.ext
  funext z
  obtain ⟨U, hz, hη, t, ht, a, ha, hDa⟩ := hD z.val
  obtain ⟨V, hz', hη', v, hv, b, hb, hEb⟩ := hE z.val
  exact (hDa ⟨z.val, hz⟩).trans <|
    (frameEquationClass_eq hz hz' hη hη' t v ht hv a b (ha.symm.trans hb)).trans
      (hEb ⟨z.val, hz'⟩).symm

theorem sectionDivisorExists_conditional : sectionDivisorExistsType.{u} := by
  classical
  intro X _ L s
  choose U hx hη t ht a ha using existsFrameEquation L s
  let D : CartierDiv X := Additive.ofMul ⟨fun x ↦ equationClass x.val (a x.val), by
    intro x
    refine ⟨U x.val, hx x.val, homOfLE le_top, a x.val, ?_⟩
    intro y
    exact frameEquationClass_eq (hx y.val) y.property (hη y.val) (hη x.val)
      (t y.val) (t x.val) (ht y.val) (ht x.val) _ _ ((ha y.val).symm.trans (ha x.val))⟩
  have hD : IsSectionDivisor s D := by
    intro x
    refine ⟨U x, hx x, hη x, t x, ht x, a x, ha x, ?_⟩
    intro y
    exact frameEquationClass_eq (hx y.val) y.property (hη y.val) (hη x)
      (t y.val) (t x) (ht y.val) (ht x) _ _ ((ha y.val).symm.trans (ha x))
  exact ⟨D, hD, fun _ hE ↦ sectionDivisors_eq hE hD⟩

private theorem sectionDivisor_scale {s t : RationalSection M} {D E : CartierDiv X}
    (a : X.functionFieldˣ) (ha : t.val = (a : X.functionField) • s.val)
    (hD : IsSectionDivisor s D) (hE : IsSectionDivisor t E) :
    E = D + principalCartierHom X (Additive.ofMul a) := by
  apply sectionDivisors_eq hE
  intro x
  obtain ⟨U, hx, hη, v, hv, b, hb, hDb⟩ := hD x
  refine ⟨U, hx, hη, v, hv, a * b, ?_, ?_⟩
  · rw [ha, hb, Units.val_mul, mul_smul]
  · intro y
    change D.toMul.val ⟨y.val, trivial⟩ * equationClass y.val a = equationClass y.val (a * b)
    rw [hDb y, map_mul]
    exact @mul_comm (CartierFiber X y.val) _ (equationClass y.val b) (equationClass y.val a)

omit [IsIntegral X] in
private theorem frame_restrict {U V : X.Opens} (i : V ⟶ U) (t : Section M U)
    (ht : IsIso (sectionMap t)) : IsIso (sectionMap (restrictSection i t)) := by
  apply (isIso_sectionMap_iff _).mpr
  intro W hWV
  have h : homOfLE hWV ≫ i = homOfLE (hWV.trans (leOfHom i)) := Subsingleton.elim _ _
  rw [LineBundles.restrictSection_comp, h]
  exact (isIso_sectionMap_iff t).mp ht W (hWV.trans (leOfHom i))

omit [IsIntegral X] in
private theorem frame_iso {N : X.Modules} {U : X.Opens} (e : M ≅ N)
    (t : Section M U) (ht : IsIso (sectionMap t)) :
    IsIso (sectionMap (e.hom.app U t)) := by
  apply (isIso_sectionMap_iff _).mpr
  intro V hVU
  have hres : restrictSection (homOfLE hVU) (e.hom.app U t) =
      e.hom.app V (restrictSection (homOfLE hVU) t) :=
    (PresheafOfModules.naturality_apply e.hom.val (homOfLE hVU).op t).symm
  rw [hres]
  simp only [← Scheme.Modules.Hom.app_smul]
  have he := ConcreteCategory.bijective_of_isIso (e.hom.app V)
  exact he.comp ((isIso_sectionMap_iff t).mp ht V hVU)

private theorem sectionDivisor_iso {N : X.Modules} (e : M ≅ N) {s : RationalSection M}
    {D : CartierDiv X} (hD : IsSectionDivisor s D) :
    ∃ t : RationalSection N, IsSectionDivisor t D := by
  let F := stalkMap e.hom (genericPoint X)
  have hF : Function.Injective F := (ConcreteCategory.bijective_of_isIso
    ((Scheme.Modules.toPresheaf X ⋙ TopCat.Presheaf.stalkFunctor Ab.{u} (genericPoint X)).map
      e.hom)).injective
  refine ⟨⟨F s.val, fun h ↦ s.property (hF (h.trans F.map_zero.symm))⟩, ?_⟩
  intro x
  obtain ⟨U, hx, hη, v, hv, a, ha, hDa⟩ := hD x
  refine ⟨U, hx, hη, e.hom.app U v, frame_iso e v hv, a, ?_, hDa⟩
  change F s.val = (a : X.functionField) • germ (genericPoint X) hη (e.hom.app U v)
  rw [ha, map_smul]
  exact congrArg (fun m ↦ (a : X.functionField) • m) (germ_map e.hom v _ hη).symm

variable {N : X.Modules}

private theorem exists_tensor_representatives
    (s : LineBundleSpecs.ModuleStalk M (genericPoint X))
    (t : LineBundleSpecs.ModuleStalk N (genericPoint X)) :
    ∃ (U : X.Opens) (hη : genericPoint X ∈ U) (v : Section M U) (w : Section N U),
      germ (genericPoint X) hη v = s ∧ germ (genericPoint X) hη w = t := by
  obtain ⟨U, hU, v, hv⟩ := M.presheaf.exists_germ_eq s
  obtain ⟨V, hVU, hV, w, hw⟩ := N.presheaf.exists_le_germ_eq t hU
  exact ⟨V, hV, restrictSection (homOfLE hVU) v, w,
    (germ_restrict v (homOfLE hVU) _ hV).trans hv, hw⟩

private theorem germ_tensor_congr {U V : X.Opens} (hU : genericPoint X ∈ U)
    (hV : genericPoint X ∈ V) (s : Section M U) (t : Section N U)
    (v : Section M V) (w : Section N V)
    (hsv : germ (genericPoint X) hU s = germ (genericPoint X) hV v)
    (htw : germ (genericPoint X) hU t = germ (genericPoint X) hV w) :
    germ (genericPoint X) hU (tensorSection M N U s t) =
      germ (genericPoint X) hV (tensorSection M N V v w) := by
  obtain ⟨A, hA, aU, aV, ha⟩ := M.presheaf.germ_eq _ hU hV s v hsv
  obtain ⟨B, hB, bU, bV, hb⟩ := N.presheaf.germ_eq _ hU hV t w htw
  let W := A ⊓ B
  have hW : genericPoint X ∈ W := ⟨hA, hB⟩
  let pA : W ⟶ A := homOfLE inf_le_left
  let pB : W ⟶ B := homOfLE inf_le_right
  have ha' : restrictSection (pA ≫ aU) s = restrictSection (pA ≫ aV) v := by
    rw [← LineBundles.restrictSection_comp, ← LineBundles.restrictSection_comp]
    exact congrArg (restrictSection pA) ha
  have hb' : restrictSection (pA ≫ aU) t = restrictSection (pA ≫ aV) w := by
    have eU : pA ≫ aU = pB ≫ bU := Subsingleton.elim _ _
    have eV : pA ≫ aV = pB ≫ bV := Subsingleton.elim _ _
    rw [eU, eV, ← LineBundles.restrictSection_comp, ← LineBundles.restrictSection_comp]
    exact congrArg (restrictSection pB) hb
  calc
    germ (genericPoint X) hU (tensorSection M N U s t) =
        germ (genericPoint X) hW (restrictSection (pA ≫ aU) (tensorSection M N U s t)) :=
      (germ_restrict _ _ _ _).symm
    _ = germ (genericPoint X) hW (restrictSection (pA ≫ aV) (tensorSection M N V v w)) := by
      rw [LineBundles.restrictSection_tensorSection, LineBundles.restrictSection_tensorSection, ha', hb']
    _ = germ (genericPoint X) hV (tensorSection M N V v w) := germ_restrict _ _ _ _

/-- The tensor of two generic elements, calculated on any common representative open. -/
private def genericTensor
    (s : LineBundleSpecs.ModuleStalk M (genericPoint X))
    (t : LineBundleSpecs.ModuleStalk N (genericPoint X)) :
    LineBundleSpecs.ModuleStalk (tensor M N) (genericPoint X) :=
  let h := exists_tensor_representatives s t
  germ (genericPoint X) h.choose_spec.choose
    (tensorSection M N h.choose h.choose_spec.choose_spec.choose
      h.choose_spec.choose_spec.choose_spec.choose)

private theorem genericTensor_eq {U : X.Opens} (hU : genericPoint X ∈ U)
    (v : Section M U) (w : Section N U) :
    genericTensor (germ (genericPoint X) hU v) (germ (genericPoint X) hU w) =
      germ (genericPoint X) hU (tensorSection M N U v w) := by
  let h := exists_tensor_representatives (germ (genericPoint X) hU v) (germ (genericPoint X) hU w)
  exact germ_tensor_congr h.choose_spec.choose hU _ _ v w
    h.choose_spec.choose_spec.choose_spec.choose_spec.1
    h.choose_spec.choose_spec.choose_spec.choose_spec.2

private theorem genericTensor_smul {U : X.Opens} (hU : genericPoint X ∈ U)
    (v : Section M U) (w : Section N U) (a b : X.functionField) :
    genericTensor (a • germ (genericPoint X) hU v) (b • germ (genericPoint X) hU w) =
      (a * b) • germ (genericPoint X) hU (tensorSection M N U v w) := by
  obtain ⟨V, hVU, hV, c, hc⟩ := X.presheaf.exists_le_germ_eq a hU
  obtain ⟨W, hWV, hW, d, hd⟩ := X.presheaf.exists_le_germ_eq b hV
  let i : W ⟶ V := homOfLE hWV
  let j : W ⟶ U := homOfLE (hWV.trans hVU)
  let c' := X.presheaf.map i.op c
  have hc' : X.presheaf.germ W (genericPoint X) hW c' = a :=
    (TopCat.Presheaf.germ_res_apply _ _ _ _ _).trans hc
  have hv : germ (genericPoint X) hW (c' • restrictSection j v) =
      a • germ (genericPoint X) hU v := by
    rw [germ_smul, germ_restrict]
    exact congrArg (fun p : X.functionField ↦ p • germ (genericPoint X) hU v) hc'
  have hw : germ (genericPoint X) hW (d • restrictSection j w) =
      b • germ (genericPoint X) hU w := by
    rw [germ_smul, germ_restrict]
    exact congrArg (fun p : X.functionField ↦ p • germ (genericPoint X) hU w) hd
  rw [← hv, ← hw, genericTensor_eq, tensorSection_smul, germ_smul, map_mul]
  rw [← LineBundles.restrictSection_tensorSection, germ_restrict]
  exact congrArg (fun p : X.functionField ↦ p • germ (genericPoint X) hU
    (tensorSection M N U v w)) (congrArg₂ (· * ·) hc' hd)

private theorem sectionDivisor_tensor {s : RationalSection M} {t : RationalSection N}
    {D E : CartierDiv X} (hD : IsSectionDivisor s D) (hE : IsSectionDivisor t E) :
    ∃ st : RationalSection (tensor M N), IsSectionDivisor st (D + E) := by
  have step (x : X) : ∃ (U : X.Opens) (_ : x ∈ U) (hη : genericPoint X ∈ U)
      (v : Section (tensor M N) U) (_ : IsIso (sectionMap v)) (a : X.functionFieldˣ),
      genericTensor s.val t.val = (a : X.functionField) • germ (genericPoint X) hη v ∧
        HasEquation (D + E) U a := by
    obtain ⟨U, hx, hη, v, hv, a, ha, hDa⟩ := hD x
    obtain ⟨V, hx', hη', w, hw, b, hb, hEb⟩ := hE x
    let W := U ⊓ V
    have hηW : genericPoint X ∈ W := ⟨hη, hη'⟩
    let i : W ⟶ U := homOfLE inf_le_left
    let j : W ⟶ V := homOfLE inf_le_right
    let v' := restrictSection i v
    let w' := restrictSection j w
    refine ⟨W, ⟨hx, hx'⟩, hηW, tensorSection M N W v' w',
      tensor_frame (frame_restrict i v hv) (frame_restrict j w hw), a * b, ?_, ?_⟩
    · rw [ha, hb]
      rw [← germ_restrict v i (genericPoint X) hηW, ← germ_restrict w j (genericPoint X) hηW]
      exact genericTensor_smul hηW v' w' a.val b.val
    · intro y
      change D.toMul.val ⟨y.val, trivial⟩ * E.toMul.val ⟨y.val, trivial⟩ =
        equationClass y.val (a * b)
      rw [hDa ⟨y.val, y.property.1⟩, hEb ⟨y.val, y.property.2⟩, map_mul]
  obtain ⟨U, _, hη, v, hv, a, h, _⟩ := step (genericPoint X)
  have hn : genericTensor s.val t.val ≠ 0 := by
    intro he
    let f := frameStalkEquiv v hv (genericPoint X) hη
    have hh : f a.val = 0 := h.symm.trans he
    exact a.ne_zero (f.injective (hh.trans f.map_zero.symm))
  exact ⟨⟨genericTensor s.val t.val, hn⟩, step⟩

section Pullback

variable {Y : Scheme.{u}} [IsIntegral Y] (f : X ⟶ Y) [IsDominant f] {N : Y.Modules}

private theorem generic_preimage {U : Y.Opens} (h : genericPoint Y ∈ U) :
    genericPoint X ∈ f ⁻¹ᵁ U := by
  change f (genericPoint X) ∈ U
  rwa [generic_image f]

private theorem pullbackGerm_congr {U V : Y.Opens}
    (hU : genericPoint Y ∈ U) (hV : genericPoint Y ∈ V)
    (v : Section N U) (w : Section N V)
    (h : germ (genericPoint Y) hU v = germ (genericPoint Y) hV w) :
    germ (genericPoint X) (generic_preimage f hU) (pullbackSection f v) =
      germ (genericPoint X) (generic_preimage f hV) (pullbackSection f w) := by
  obtain ⟨W, hW, i, j, hij⟩ := N.presheaf.germ_eq _ hU hV v w h
  have he : pullbackSection f (restrictSection i v) = pullbackSection f (restrictSection j w) :=
    congrArg (pullbackSection f) hij
  have he' :
      restrictSection ((Opens.map f.base).map i) (pullbackSection f v) =
        restrictSection ((Opens.map f.base).map j) (pullbackSection f w) :=
    (pullbackSection_res f i v).symm.trans (he.trans (pullbackSection_res f j w))
  apply (germ_restrict (pullbackSection f v) ((Opens.map f.base).map i)
    (genericPoint X) (generic_preimage f hW)).symm.trans
  apply (congrArg (germ (genericPoint X) (generic_preimage f hW)) he').trans
  exact germ_restrict (pullbackSection f w) ((Opens.map f.base).map j)
    (genericPoint X) (generic_preimage f hW)

private def genericPullback (s : LineBundleSpecs.ModuleStalk N (genericPoint Y)) :
    LineBundleSpecs.ModuleStalk ((Scheme.Modules.pullback f).obj N) (genericPoint X) :=
  let h := N.presheaf.exists_germ_eq s
  germ (genericPoint X) (generic_preimage f h.choose_spec.choose)
    (pullbackSection f h.choose_spec.choose_spec.choose)

private theorem genericPullback_germ {U : Y.Opens} (hU : genericPoint Y ∈ U) (v : Section N U) :
    genericPullback f (germ (genericPoint Y) hU v) =
      germ (genericPoint X) (generic_preimage f hU) (pullbackSection f v) := by
  let h := N.presheaf.exists_germ_eq (germ (genericPoint Y) hU v)
  exact pullbackGerm_congr f h.choose_spec.choose hU _ v h.choose_spec.choose_spec.choose_spec

private theorem pullbackCoefficient {U : Y.Opens} (hU : genericPoint Y ∈ U) (a : Γ(Y, U)) :
    functionFieldPullback f (Y.presheaf.germ U (genericPoint Y) hU a) =
      X.presheaf.germ (f ⁻¹ᵁ U) (genericPoint X) (generic_preimage f hU) (f.app U a) := by
  simp only [functionFieldPullback, RingHom.comp_apply]
  change f.stalkMap (genericPoint X)
      ((Y.presheaf.stalkCongr (Inseparable.of_eq (generic_image f).symm)).hom
        (Y.presheaf.germ U (genericPoint Y) hU a)) = _
  rw [← f.germ_stalkMap_apply U (genericPoint X) (generic_preimage f hU)]
  exact congrArg (f.stalkMap (genericPoint X))
    (Y.presheaf.germ_stalkSpecializes_apply hU
      (Inseparable.of_eq (generic_image f).symm).ge a)

private theorem genericPullback_smul_germ {U : Y.Opens} (hU : genericPoint Y ∈ U)
    (v : Section N U) (a : Y.functionField) :
    genericPullback f (a • germ (genericPoint Y) hU v) =
      functionFieldPullback f a • germ (genericPoint X) (generic_preimage f hU) (pullbackSection f v) := by
  obtain ⟨V, hVU, hV, b, hb⟩ := Y.presheaf.exists_le_germ_eq a hU
  let i : V ⟶ U := homOfLE hVU
  have hv : germ (genericPoint Y) hV (b • restrictSection i v) =
      a • germ (genericPoint Y) hU v := by
    rw [germ_smul, germ_restrict]
    exact congrArg (fun q : Y.functionField ↦ q • germ (genericPoint Y) hU v) hb
  have hp : pullbackSection f (b • restrictSection i v) =
      f.app V b • pullbackSection f (restrictSection i v) :=
    Scheme.Modules.Hom.app_smul ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N) _ _
  rw [← hv, genericPullback_germ, hp, germ_smul, pullbackSection_res, germ_restrict]
  exact congrArg (fun q : X.functionField ↦
    q • germ (genericPoint X) (generic_preimage f hU) (pullbackSection f v))
    ((pullbackCoefficient f hV b).symm.trans (congrArg (functionFieldPullback f) hb))

private theorem sectionDivisor_pullback {s : RationalSection N}
    {D : CartierDiv Y} (hD : IsSectionDivisor s D) :
    ∃ t : RationalSection ((Scheme.Modules.pullback f).obj N),
      IsSectionDivisor t (CartierAndWeilDivisors.pullbackCartier f D) := by
  have step (x : X) : ∃ (U : X.Opens) (_ : x ∈ U) (hη : genericPoint X ∈ U)
      (v : Section ((Scheme.Modules.pullback f).obj N) U) (_ : IsIso (sectionMap v))
      (a : X.functionFieldˣ), genericPullback f s.val = (a : X.functionField) •
        germ (genericPoint X) hη v ∧ HasEquation (CartierAndWeilDivisors.pullbackCartier f D) U a := by
    obtain ⟨U, hxU, hη, v, hv, a, ha, hDa⟩ := hD (f x)
    refine ⟨f ⁻¹ᵁ U, hxU, generic_preimage f hη, pullbackSection f v,
      pullback_frame f v hv, Units.map (functionFieldPullback f).toMonoidHom a, ?_,
      CartierAndWeilDivisors.pullbackCartier_equation f D U a hDa⟩
    rw [ha]
    exact genericPullback_smul_germ f hη v a.val
  obtain ⟨U, _, hη, v, hv, a, he, _⟩ := step (genericPoint X)
  have hn : genericPullback f s.val ≠ 0 := by
    intro h
    let E := frameStalkEquiv v hv (genericPoint X) hη
    have hz : E a.val = 0 := he.symm.trans h
    exact a.ne_zero (E.injective (hz.trans E.map_zero.symm))
  exact ⟨⟨genericPullback f s.val, hn⟩, step⟩

end Pullback

variable [IsLocallyNoetherian X]

theorem divisorCycleExists_conditional : divisorCycleExistsType.{u} := by
  classical
  intro X _ _ D
  choose U hx a ha using CartierAndWeilDivisors.exists_equation D
  let coeff (x : X) := Scheme.ord (a x).val x
  have hcoeff (x : X) {V : X.Opens} (hxV : x ∈ V) (b : X.functionFieldˣ)
      (hb : HasEquation D V b) : coeff x = Scheme.ord b.val x :=
    order_eq_of_equationClass x (a x) b ((ha x ⟨x, hx x⟩).symm.trans (hb ⟨x, hxV⟩))
  let W : WeilDiv X := ⟨⟨coeff, Set.subset_univ _, by
    intro x _
    obtain ⟨V, hV, hfin⟩ := CartierAndWeilDivisors.principalWeilLocallyFinite X (a x) x
    refine ⟨(U x : Set X) ∩ V, Filter.inter_mem ((U x).isOpen.mem_nhds (hx x)) hV, hfin.subset ?_⟩
    intro y hy
    exact ⟨hy.1.2, fun hzero ↦ hy.2 ((hcoeff y hy.1.1 (a x) (ha x)).trans hzero)⟩⟩,
    fun x hx' ↦ by
      by_contra hn
      exact hx' (Scheme.ord_eq_zero_of_coheight_neq_one hn _)⟩
  refine ⟨W, fun x _ hxV b hb ↦ hcoeff x hxV b hb, ?_⟩
  intro E hE
  apply Subtype.ext
  ext x
  exact hE x (U x) (hx x) (a x) (ha x)

theorem sectionChange_conditional : sectionChangeType.{u} := by
  intro X _ _ L s t a ha D E W V hD hE hW hV
  have he := sectionDivisor_scale a ha hD hE
  funext x
  obtain ⟨U, hx, b, hb⟩ := CartierAndWeilDivisors.exists_equation D x
  have hba : HasEquation E U (b * a) := by
    rw [he]
    intro y
    change D.toMul.val ⟨y.val, trivial⟩ * equationClass y.val a = equationClass y.val (b * a)
    rw [hb y, map_mul]
  change V.val x - W.val x = Scheme.ord a.val x
  rw [hV x U hx (b * a) hba, hW x U hx b hb, Units.val_mul, Scheme.ord_mul b.ne_zero a.ne_zero]
  omega

omit [IsLocallyNoetherian X] in
/-- The generic fibre of a line bundle is one-dimensional. -/
private theorem rationalSections_differ (L : LineBundle X) (s t : RationalSection L.val) :
    ∃ a : X.functionFieldˣ, t.val = (a : X.functionField) • s.val := by
  obtain ⟨U, hη, v, hv⟩ := existsFrame L (genericPoint X)
  let e := frameStalkEquiv v hv (genericPoint X) hη
  let b := e.symm s.val
  let c := e.symm t.val
  have hb : b ≠ 0 := by
    intro h
    apply s.property
    calc
      s.val = e b := (e.apply_symm_apply _).symm
      _ = 0 := by rw [h, map_zero]
  have hc : c ≠ 0 := by
    intro h
    apply t.property
    calc
      t.val = e c := (e.apply_symm_apply _).symm
      _ = 0 := by rw [h, map_zero]
  refine ⟨Units.mk0 (c / b) (div_ne_zero hc hb), ?_⟩
  change t.val = (c / b) • s.val
  calc
    t.val = e c := (e.apply_symm_apply _).symm
    _ = e ((c / b) • b) := by rw [smul_eq_mul, div_mul_cancel₀ _ hb]
    _ = (c / b) • s.val := by rw [map_smul, e.apply_symm_apply]

end Integral

variable {Y Z : Scheme.{u}}

private theorem principalImage_add [CompactSpace X] {Z : Scheme.{u}}
    (i : Z ⟶ X) [IsClosedImmersion i] (r : ℤ) (W V : WeilDiv Z) :
    principalImage r i (W + V) = principalImage r i W + principalImage r i V := by
  classical
  apply Finsupp.ext
  intro y
  simp only [principalImage, cutCycle_apply, Finsupp.add_apply, AlgebraicCycle.map,
    Function.locallyFinsupp.map_apply]
  have hfin : (i ⁻¹' {(y : X)}).Finite :=
    (Set.finite_singleton _).preimage i.isClosedEmbedding.injective.injOn
  simp only [AddSubgroup.coe_add, Function.locallyFinsuppWithin.coe_add, Pi.add_apply, add_mul]
  exact finsum_mem_add_distrib hfin

/-- The Chow class of the divisor on a generator is independent of its rational section. -/
theorem generatorClass_eq [IsNoetherian X] [IsIntegral Z] (i : Z ⟶ X) [IsClosedImmersion i]
    (r : ℤ) (hd : HasDimension (topologicalKrullDim Z) (r + 1))
    (L : LineBundle Z) (s t : RationalSection L.val)
    (D E : CartierDiv Z) (W V : WeilDiv Z)
    (hD : IsSectionDivisor s D) (hE : IsSectionDivisor t E)
    (hW : letI := LocallyOfFiniteType.isLocallyNoetherian i; IsDivisorCycle D W)
    (hV : letI := LocallyOfFiniteType.isLocallyNoetherian i; IsDivisorCycle E V) :
    cycleClass r (principalImage r i W) = cycleClass r (principalImage r i V) := by
  let := LocallyOfFiniteType.isLocallyNoetherian i
  obtain ⟨a, ha⟩ := rationalSections_differ L s t
  let A := CartierAndWeilDivisors.principalWeil Z (Additive.ofMul a)
  have hA : V - W = A := by
    apply Subtype.ext
    ext x
    exact congrFun (sectionChange_conditional L s t a ha D E W V hD hE hW hV) x
  have h0 : cycleClass r (principalImage r i A) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr
      (ChowCycleGroups.principalWeil_mem_rationalEquivalence i r hd a)
  have hVA : V = W + A := by rw [← hA]; abel
  rw [hVA, principalImage_add, map_add, h0, add_zero]


/-- Extend the value on the canonical reduced closures by linearity. -/
noncomputable def chernOnCycles [IsNoetherian X] (L : LineBundle X) (r : ℤ) :
    Cycles X r →+ Chow X (r - 1) :=
  Finsupp.liftAddHom fun x ↦ zmultiplesHom _ <| by
    let Z := reducedClosure x.val
    let i : Z ⟶ X := reducedClosureι x.val
    letI : IsIntegral Z := ChowCycleGroups.reducedClosureIntegral x.val
    letI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian i
    let M : LineBundle Z :=
      ⟨(Scheme.Modules.pullback i).obj L.val, LineBundles.pullbackIsLineBundle i _ L.property⟩
    let s := Classical.choice (rationalSectionExists_conditional M)
    let D := (sectionDivisorExists_conditional M s).exists.choose
    let W := (divisorCycleExists_conditional D).exists.choose
    exact cycleClass (r - 1) (principalImage (r - 1) i W)

/-- The canonical representative formula on each reduced closure, with any choice
of nonzero rational section. -/
theorem chernOnCycles_single [IsNoetherian X] (L : LineBundle X) (r : ℤ) (x : CyclePoint X r) :
    let Z := reducedClosure x.val
    let i : Z ⟶ X := reducedClosureι x.val
    letI : IsIntegral Z := ChowCycleGroups.reducedClosureIntegral x.val
    letI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian i
    ∀ (s : RationalSection ((Scheme.Modules.pullback i).obj L.val))
      (D : CartierDiv Z) (W : WeilDiv Z),
      IsSectionDivisor s D → IsDivisorCycle D W →
      chernOnCycles L r (Finsupp.single x 1) =
        cycleClass (r - 1) (principalImage (r - 1) i W) := by
  dsimp only
  intro s D W hD hW
  unfold chernOnCycles
  rw [Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, one_zsmul]
  let Z := reducedClosure x.val
  let i : Z ⟶ X := reducedClosureι x.val
  letI : IsIntegral Z := ChowCycleGroups.reducedClosureIntegral x.val
  letI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian i
  let M : LineBundle Z :=
    ⟨(Scheme.Modules.pullback i).obj L.val, LineBundles.pullbackIsLineBundle i _ L.property⟩
  let s₀ := Classical.choice (rationalSectionExists_conditional M)
  let D₀ := (sectionDivisorExists_conditional M s₀).exists.choose
  let W₀ := (divisorCycleExists_conditional D₀).exists.choose
  have hd : HasDimension (topologicalKrullDim Z) (r - 1 + 1) := by
    rw [sub_add_cancel, ChowCycleGroups.reducedClosureDimension]
    exact x.property
  exact generatorClass_eq i (r - 1) hd M s₀ s D₀ D W₀ W
    (sectionDivisorExists_conditional M s₀).exists.choose_spec hD (divisorCycleExists_conditional D₀).exists.choose_spec hW

private theorem cyclesHom_ext [AddCommGroup G] {r : ℤ} {F H : Cycles X r →+ G}
    (h : ∀ x : CyclePoint X r, F (Finsupp.single x 1) = H (Finsupp.single x 1)) :
    F = H := by
  apply Finsupp.addHom_ext'
  intro x
  apply AddMonoidHom.ext_int
  exact h x

private theorem chernOnCycles_unique [IsNoetherian X] (L : LineBundle X) (r : ℤ)
    {C E : Cycles X r →+ Chow X (r - 1)}
    (hC : IsChernOnCycles L r C) (hE : IsChernOnCycles L r E) : C = E := by
  apply cyclesHom_ext
  intro x
  let Z := reducedClosure x.val
  let i : Z ⟶ X := reducedClosureι x.val
  letI : IsIntegral Z := ChowCycleGroups.reducedClosureIntegral x.val
  letI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian i
  let M : LineBundle Z :=
    ⟨(Scheme.Modules.pullback i).obj L.val, LineBundles.pullbackIsLineBundle i _ L.property⟩
  obtain ⟨s⟩ := rationalSectionExists_conditional M
  obtain ⟨D, hD, _⟩ := sectionDivisorExists_conditional M s
  obtain ⟨W, hW, _⟩ := divisorCycleExists_conditional D
  have hi : i (genericPoint Z) = x.val := reducedClosure_genericImage x.val
  have hh : HasDimension (pointDim (i (genericPoint Z))) r := hi.symm ▸ x.property
  have hx : (⟨i (genericPoint Z), hh⟩ : CyclePoint X r) = x := Subtype.ext hi
  rw [← hx]
  exact (hC i hh s D W hD hW).trans (hE i hh s D W hD hW).symm

private theorem divisorCycle_add {Z : Scheme.{u}} [IsIntegral Z] [IsLocallyNoetherian Z]
    {D E : CartierDiv Z} {A B : WeilDiv Z} (hA : IsDivisorCycle D A) (hB : IsDivisorCycle E B) :
    IsDivisorCycle (D + E) (A + B) := by
  intro x U hx g hg
  obtain ⟨V, hxV, a, ha⟩ := CartierAndWeilDivisors.exists_equation D x
  obtain ⟨W, hxW, b, hb⟩ := CartierAndWeilDivisors.exists_equation E x
  have he : equationClass x (a * b) = equationClass x g := by
    rw [map_mul, ← ha ⟨x, hxV⟩, ← hb ⟨x, hxW⟩]
    exact hg ⟨x, hx⟩
  calc
    (A + B).val x = A.val x + B.val x := rfl
    _ = Scheme.ord a.val x + Scheme.ord b.val x := by rw [hA x V hxV a ha, hB x W hxW b hb]
    _ = Scheme.ord (a * b).val x := (Scheme.ord_mul a.ne_zero b.ne_zero).symm
    _ = Scheme.ord g.val x := order_eq_of_equationClass x _ _ he

private theorem chowHom_ext {G : Type*} [AddCommGroup G] [IsNoetherian X] {r : ℤ}
    {C E : Chow X r →+ G}
    (h : ∀ x : CyclePoint X r,
      C (cycleClass r (Finsupp.single x 1)) = E (cycleClass r (Finsupp.single x 1))) : C = E := by
  have heq : C.comp (cycleClass r) = E.comp (cycleClass r) := cyclesHom_ext h
  apply AddMonoidHom.ext
  intro a
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk'_surjective (RationalEquivalence X r) a
  exact DFunLike.congr_fun heq b

private theorem chernOnCycles_congr [IsNoetherian X] {L M : LineBundle X} (e : L.val ≅ M.val)
    {r : ℤ} {C : Cycles X r →+ Chow X (r - 1)}
    (hC : IsChernOnCycles L r C) : IsChernOnCycles M r C := by
  intro Z i _ _ h
  let := LocallyOfFiniteType.isLocallyNoetherian i
  intro s D A hD hA
  obtain ⟨t, ht⟩ := sectionDivisor_iso ((Scheme.Modules.pullback i).mapIso e.symm) hD
  exact hC i h t D A ht hA

theorem respectsIsomorphism_conditional : respectsIsomorphismType.{u} := by
  intro k _ X p _ _ L M ⟨e⟩ r C E hC hE
  let := _root_.SchemeFoundations.Specs.ProperPushforwardOnChow.noetherianOfFiniteType p
  have h := chernOnCycles_unique M r (chernOnCycles_congr e hC) hE
  apply AddMonoidHom.ext
  intro a
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk'_surjective (RationalEquivalence X r) a
  exact DFunLike.congr_fun h b

theorem tensorAdditivity_conditional : tensorAdditivityType.{u} := by
  intro k _ X p _ _ L M N ⟨e⟩ r C E F hC hE hF
  let := _root_.SchemeFoundations.Specs.ProperPushforwardOnChow.noetherianOfFiniteType p
  apply chowHom_ext
  intro x
  let Z := reducedClosure x.val
  let i : Z ⟶ X := reducedClosureι x.val
  let := ChowCycleGroups.reducedClosureIntegral x.val
  let := LocallyOfFiniteType.isLocallyNoetherian i
  let L' : LineBundle Z :=
    ⟨(Scheme.Modules.pullback i).obj L.val, LineBundles.pullbackIsLineBundle i _ L.property⟩
  let M' : LineBundle Z :=
    ⟨(Scheme.Modules.pullback i).obj M.val, LineBundles.pullbackIsLineBundle i _ M.property⟩
  obtain ⟨s⟩ := rationalSectionExists_conditional L'
  obtain ⟨t⟩ := rationalSectionExists_conditional M'
  obtain ⟨D, hD, _⟩ := sectionDivisorExists_conditional L' s
  obtain ⟨G, hG, _⟩ := sectionDivisorExists_conditional M' t
  obtain ⟨A, hA, _⟩ := divisorCycleExists_conditional D
  obtain ⟨B, hB, _⟩ := divisorCycleExists_conditional G
  obtain ⟨st, hst⟩ := sectionDivisor_tensor hD hG
  obtain ⟨d⟩ := LineBundles.linePullbackTensor i L.val M.val L.property M.property
  obtain ⟨v, hv⟩ := sectionDivisor_iso (((Scheme.Modules.pullback i).mapIso e) ≪≫ d).symm hst
  have hi : i (genericPoint Z) = x.val := reducedClosure_genericImage x.val
  have hh : HasDimension (pointDim (i (genericPoint Z))) r := hi.symm ▸ x.property
  have hx : (⟨i (genericPoint Z), hh⟩ : CyclePoint X r) = x := Subtype.ext hi
  rw [← hx]
  have h₁ := hC i hh s D A hD hA
  have h₂ := hE i hh t G B hG hB
  have h₃ := hF i hh v (D + G) (A + B) hv (divisorCycle_add hA hB)
  change F.comp (cycleClass r) (Finsupp.single ⟨i (genericPoint Z), hh⟩ 1) =
    C.comp (cycleClass r) (Finsupp.single ⟨i (genericPoint Z), hh⟩ 1) +
      E.comp (cycleClass r) (Finsupp.single ⟨i (genericPoint Z), hh⟩ 1)
  rw [h₁, h₂, h₃, principalImage_add, map_add]

/-- The quotient construction and its uniqueness given a map on cycles that kills the relations. -/
theorem chernAction_of_cycleDescent [IsNoetherian X] (L : LineBundle X) (r : ℤ)
    (C : Cycles X r →+ Chow X (r - 1)) (hC : IsChernOnCycles L r C)
    (h : RationalEquivalence X r ≤ C.ker) : ∃! F, IsChernAction L r F := by
  let F : Chow X r →+ Chow X (r - 1) := QuotientAddGroup.lift (RationalEquivalence X r) C h
  have hF : F.comp (cycleClass r) = C := rfl
  refine ⟨F, hF.symm ▸ hC, ?_⟩
  intro E hE
  have heq : E.comp (cycleClass r) = F.comp (cycleClass r) :=
    chernOnCycles_unique L r hE (hF.symm ▸ hC)
  apply AddMonoidHom.ext
  intro a
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk'_surjective (RationalEquivalence X r) a
  exact DFunLike.congr_fun heq b

/-- The projection formula passes from cycles to Chow classes by surjectivity. -/
theorem properProjection_of_cycles (h : properCycleProjectionType.{u}) :
    properProjectionType.{u} := by
  intro k _ X Y p _ _ f _ L M e r C E P Q hC hE hP hQ
  let := _root_.SchemeFoundations.Specs.ProperPushforwardOnChow.noetherianOfFiniteType p
  let := _root_.SchemeFoundations.Specs.ProperPushforwardOnChow.noetherianOfFiniteType (f ≫ p)
  have hcycles := h p f L M e r (C.comp (cycleClass r)) (E.comp (cycleClass r)) Q hC hE hQ
  apply AddMonoidHom.ext
  intro a
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk'_surjective (RationalEquivalence X r) a
  have hp : P (cycleClass r b) = cycleClass r (properPush f r b) := DFunLike.congr_fun hP b
  change Q (E (cycleClass r b)) = C (P (cycleClass r b))
  rw [hp]
  exact DFunLike.congr_fun hcycles b

/-- The norm calculation for the Weil cycle of the pullback of a Cartier divisor. -/
theorem push_pulledCartier_eq_degree {k : Type u} [Field k] {V W : Scheme.{u}}
    [IsIntegral V] [IsIntegral W] (p : W ⟶ Spec (.of k))
    [LocallyOfFiniteType p] [QuasiCompact p] (f : V ⟶ W) [IsProper f] [IsDominant f]
    (hd : topologicalKrullDim V = topologicalKrullDim W)
    (D : CartierDiv W) (A : WeilDiv V) (B : WeilDiv W)
    (hA : let := LocallyOfFiniteType.isLocallyNoetherian (f ≫ p)
      IsDivisorCycle (CartierAndWeilDivisors.pullbackCartier f D) A)
    (hB : let := LocallyOfFiniteType.isLocallyNoetherian p; IsDivisorCycle D B) :
    letI := (genericStalkMap f).hom.toAlgebra
    AlgebraicCycle.map f pointDim pointDim A.val =
      (Module.finrank W.functionField V.functionField : ℤ) • B.val := by
  classical
  letI := (genericStalkMap f).hom.toAlgebra
  let := LocallyOfFiniteType.isLocallyNoetherian (f ≫ p)
  let := LocallyOfFiniteType.isLocallyNoetherian p
  obtain ⟨hfinite, hnorm⟩ := ProperPushforwardOnChow.pushPrincipalNorm p f hd
  let := hfinite
  ext y
  obtain ⟨U, hy, a, ha⟩ := CartierAndWeilDivisors.exists_equation D y
  let b := Units.map (functionFieldPullback f).toMonoidHom a
  let C := CartierAndWeilDivisors.principalWeil V (Additive.ofMul b)
  have hlocal : ∀ x : V, f x = y → A.val x = C.val x := by
    intro x hx
    exact hA x (f ⁻¹ᵁ U) (show f x ∈ U from hx ▸ hy) b
      (CartierAndWeilDivisors.pullbackCartier_equation f D U a ha)
  have hmap : AlgebraicCycle.map f pointDim pointDim A.val y =
      AlgebraicCycle.map f pointDim pointDim C.val y := by
    rw [map_apply_eq_finsum, map_apply_eq_finsum]
    exact finsum_congr fun x ↦ congrArg
      (fun c : ℤ ↦ (AlgebraicCycle.mapCoeff f pointDim pointDim x.val : ℤ) * c)
      (hlocal x.val x.property)
  rw [hmap, hnorm b C (fun _ ↦ rfl)]
  have hNb : Algebra.norm W.functionField b.val =
      a.val ^ Module.finrank W.functionField V.functionField :=
    Algebra.norm_algebraMap a.val
  rw [hNb, ord_pow]
  change _ = (Module.finrank W.functionField V.functionField : ℤ) * B.val y
  rw [hB y U hy a ha]

/-- When the dimension drops, no component of a pulled-back Cartier divisor
can push forward in its original dimension. -/
theorem push_pulledCartier_eq_zero {k : Type u} [Field k] {V W : Scheme.{u}}
    [IsIntegral V] [IsIntegral W] (p : W ⟶ Spec (.of k))
    [LocallyOfFiniteType p] [QuasiCompact p] (f : V ⟶ W) [IsProper f] [IsDominant f]
    (hd : topologicalKrullDim W < topologicalKrullDim V)
    (D : CartierDiv W) (A : WeilDiv V)
    (hA : let := LocallyOfFiniteType.isLocallyNoetherian (f ≫ p)
      IsDivisorCycle (CartierAndWeilDivisors.pullbackCartier f D) A) :
    AlgebraicCycle.map f pointDim pointDim A.val = 0 := by
  classical
  let := LocallyOfFiniteType.isLocallyNoetherian (f ≫ p)
  obtain ⟨n, hn, _⟩ := IntegralSchemeDimension.dimension k V (f ≫ p)
  obtain ⟨m, hm, _⟩ := IntegralSchemeDimension.dimension k W p
  rw [hm, hn] at hd
  have hm_lt : m < n := by exact_mod_cast hd
  ext y
  change AlgebraicCycle.map f pointDim pointDim A.val y = 0
  apply map_eq_zero_of_pointDim
  intro x hxy hx he
  by_cases hy : y = genericPoint W
  · obtain ⟨U, hU, a, ha⟩ := CartierAndWeilDivisors.exists_equation D (genericPoint W)
    let b := Units.map (functionFieldPullback f).toMonoidHom a
    have hgen := hxy.trans hy
    have hax := hA x (f ⁻¹ᵁ U) (show f x ∈ U from hgen.symm ▸ hU) b
      (CartierAndWeilDivisors.pullbackCartier_equation f D U a ha)
    exact hx (hax.trans (order_pullback_zero_over_generic f x hgen a))
  · have hlt := pointDim_lt_of_ne_generic p m hm y hy
    have hdim := (weil_support_dim (f ≫ p) n hn A) hx
    rw [← he, hdim.2] at hlt
    have hlt' : ((n : ℤ) - 1).toNat < m := by exact_mod_cast hlt
    omega

private theorem residueDegree_generic {V W : Scheme.{u}} [IsIntegral V] [IsIntegral W]
    (g : V ⟶ W) [IsDominant g] :
    letI := (genericStalkMap g).hom.toAlgebra
    g.residueDegree (genericPoint V) = Module.finrank W.functionField V.functionField := by
  letI := (genericStalkMap g).hom.toAlgebra
  let η := genericPoint V
  letI := (g.residueFieldMap η).hom.toAlgebra
  let c := (W.presheaf.stalkCongr (Inseparable.of_eq (generic_image g).symm)).hom
  let l : W.functionField ⟶ W.residueField (g η) := c ≫ W.residue (g η)
  let r : V.functionField ⟶ V.residueField η := V.residue η
  let eW := RingEquiv.ofBijective l.hom
    ⟨l.hom.injective, (W.residue_surjective _).comp (ConcreteCategory.bijective_of_isIso c).surjective⟩
  let eV := RingEquiv.ofBijective r.hom ⟨r.hom.injective, V.residue_surjective η⟩
  change Module.finrank (W.residueField (g η)) (V.residueField η) =
    Module.finrank W.functionField V.functionField
  symm
  apply Algebra.finrank_eq_of_equiv_equiv eW eV
  ext a
  exact congrArg (fun F : W.presheaf.stalk (g η) ⟶ V.residueField η ↦ F (c a))
    (Scheme.residue_residueFieldMap g η)

private theorem principalImage_of_composite {k : Type u} [Field k] {X Y V W : Scheme.{u}}
    [IsIntegral V] (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (i : V ⟶ X) (f : X ⟶ Y) (g : V ⟶ W) (j : W ⟶ Y)
    [IsClosedImmersion i] [IsProper f] [IsProper g] [IsClosedImmersion j]
    (h : g ≫ j = i ≫ f) (r : ℤ)
    (hd : HasDimension (topologicalKrullDim V) (r + 1)) (A : WeilDiv V) :
    letI := QuasiCompact.compactSpace_of_compactSpace p
    letI := QuasiCompact.compactSpace_of_compactSpace (f ≫ p)
    letI := QuasiCompact.compactSpace_of_compactSpace (j ≫ p)
    properPush f r (principalImage r i A) =
      properPush j r (cutCycle r (AlgebraicCycle.map g pointDim pointDim A.val)) := by
  let := QuasiCompact.compactSpace_of_compactSpace p
  let := QuasiCompact.compactSpace_of_compactSpace (f ≫ p)
  let := QuasiCompact.compactSpace_of_compactSpace (i ≫ f ≫ p)
  let := QuasiCompact.compactSpace_of_compactSpace (j ≫ p)
  rw [principalImage_eq_properPush (f ≫ p) i r hd A, ← AddMonoidHom.comp_apply,
    ← ProperPushforwardOnChow.properPushComp p i f r, ← properPush_congr h r,
    ProperPushforwardOnChow.properPushComp p g j r, AddMonoidHom.comp_apply,
    properPush_cutWeil (j ≫ p) g r hd A]

private theorem cutCycle_zsmul [CompactSpace X] (r : ℤ) (n : ℤ) (A : AlgebraicCycle X ℤ) :
    cutCycle r (n • A) = n • cutCycle r A := by
  ext x
  rfl

theorem properCycleProjection_conditional : properCycleProjectionType.{u} := by
  classical
  intro k _ X Y p _ _ f _ L M ⟨e⟩ r C E P hC hE hP
  let := _root_.SchemeFoundations.Specs.ProperPushforwardOnChow.noetherianOfFiniteType p
  let := _root_.SchemeFoundations.Specs.ProperPushforwardOnChow.noetherianOfFiniteType (f ≫ p)
  apply cyclesHom_ext
  intro x
  let V := reducedClosure x.val
  let i : V ⟶ X := reducedClosureι x.val
  let h : V ⟶ Y := i ≫ f
  let W := h.image
  let j : W ⟶ Y := h.imageι
  let g : V ⟶ W := h.toImage
  have hgj : g ≫ j = i ≫ f := h.toImage_imageι
  letI : IsIntegral V := ChowCycleGroups.reducedClosureIntegral x.val
  letI : IsIntegral W := integral_image h
  letI : IsProper g := by
    letI : IsProper (g ≫ j) := hgj.symm ▸ (inferInstance : IsProper h)
    exact IsProper.of_comp g j
  letI : IsDominant g := inferInstanceAs (IsDominant h.toImage)
  letI : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian i
  letI : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian j
  letI : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace (j ≫ p)
  have hi : i (genericPoint V) = x.val := reducedClosure_genericImage x.val
  have hj : j (genericPoint W) = f x.val := by
    rw [← generic_image g]
    change (g ≫ j) (genericPoint V) = _
    rw [hgj, Scheme.Hom.comp_apply, hi]
  have hv : HasDimension (topologicalKrullDim V) r := by
    rw [← pointDim_generic V, ← pointDim_closed i, hi]
    exact x.property
  have hi' : HasDimension (pointDim (i (genericPoint V))) r := hi.symm ▸ x.property
  have hx : (⟨i (genericPoint V), hi'⟩ : CyclePoint X r) = x := Subtype.ext hi
  have hdim : topologicalKrullDim W ≤ topologicalKrullDim V := by
    simpa only [generic_image g, pointDim_generic] using pointDim_map_le (j ≫ p) g (genericPoint V)
  let L' := LineBundles.pullbackLineBundle j L
  obtain ⟨s⟩ := rationalSectionExists_conditional L'
  obtain ⟨D, hD, _⟩ := sectionDivisorExists_conditional L' s
  obtain ⟨B, hB, _⟩ := divisorCycleExists_conditional D
  obtain ⟨t, ht⟩ := sectionDivisor_pullback g hD
  let e' : (Scheme.Modules.pullback g).obj L'.val ≅ (Scheme.Modules.pullback i).obj M.val :=
    (Scheme.Modules.pullbackComp g j).app L.val ≪≫
      (Scheme.Modules.pullbackCongr hgj).app L.val ≪≫
      (Scheme.Modules.pullbackComp i f).symm.app L.val ≪≫ (Scheme.Modules.pullback i).mapIso e.symm
  obtain ⟨t', ht'⟩ := sectionDivisor_iso e' ht
  obtain ⟨A, hA, _⟩ := divisorCycleExists_conditional (CartierAndWeilDivisors.pullbackCartier g D)
  have hdegree : f.residueDegree x.val = g.residueDegree (genericPoint V) := by
    have hh := congrArg (fun m : V ⟶ Y ↦ m.residueDegree (genericPoint V)) hgj
    simpa only [residueDegree_comp, residueDegree_preimmersion i, residueDegree_preimmersion j,
      hi, mul_one, one_mul] using hh.symm
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, ← hx, hE i hi' t' _ A ht' hA]
  have hP' : P (cycleClass (r - 1) (principalImage (r - 1) i A)) =
      cycleClass (r - 1) (properPush f (r - 1) (principalImage (r - 1) i A)) :=
    DFunLike.congr_fun hP _
  rw [hP', principalImage_of_composite p i f g j hgj (r - 1) (by simpa using hv) A,
    hx, properPush_single, one_zsmul]
  obtain heq | hlt := hdim.eq_or_lt
  · have hy : HasDimension (pointDim (f x.val)) r := by
      rw [← hj, pointDim_closed j, pointDim_generic W, heq]
      exact hv
    have hy' : HasDimension (pointDim (j (genericPoint W))) r := hj.symm ▸ hy
    have hy'' : (⟨f x.val, hy⟩ : CyclePoint Y r) = ⟨j (genericPoint W), hy'⟩ := Subtype.ext hj.symm
    have hw : HasDimension (topologicalKrullDim W) ((r - 1) + 1) := by
      simpa only [heq, sub_add_cancel] using hv
    letI := (genericStalkMap g).hom.toAlgebra
    rw [show pushGenerator f x = Finsupp.single ⟨f x.val, hy⟩ (f.residueDegree x.val : ℤ) by
          simp [pushGenerator, hy],
      hy'', ← Finsupp.smul_single_one, map_zsmul, hC j hy' s D B hD hB,
      push_pulledCartier_eq_degree (j ≫ p) g heq.symm D A B hA hB, cutCycle_zsmul,
      map_zsmul, map_zsmul, ← principalImage_eq_properPush p j (r - 1) hw B]
    rw [hdegree, residueDegree_generic]
  · have hy : ¬ HasDimension (pointDim (f x.val)) r := by
      rw [← hj, pointDim_closed j, pointDim_generic W]
      intro hy
      exact hlt.ne (hy.2.trans hv.2.symm)
    rw [show pushGenerator f x = 0 by simp [pushGenerator, hy],
      push_pulledCartier_eq_zero (j ≫ p) g hlt D A hA]
    have hzero : cutCycle (r - 1) (0 : AlgebraicCycle W ℤ) = 0 := by
      ext z
      rfl
    rw [hzero, map_zero, map_zero, map_zero]

theorem properProjection_conditional : properProjectionType.{u} :=
  properProjection_of_cycles properCycleProjection_conditional


theorem chernOnCycles_correct {k : Type u} [Field k] (p : X ⟶ Spec (.of k))
    [LocallyOfFiniteType p] [QuasiCompact p] :
    let := _root_.SchemeFoundations.Specs.ProperPushforwardOnChow.noetherianOfFiniteType p
    ∀ (L : LineBundle X) (r : ℤ), IsChernOnCycles L r (chernOnCycles L r) := by
  classical
  intro _ L r Z i _ _ h
  let := LocallyOfFiniteType.isLocallyNoetherian i
  intro s D A hD hA
  let x : CyclePoint X r := ⟨i (genericPoint Z), h⟩
  let V := reducedClosure x.val
  let j : V ⟶ X := reducedClosureι x.val
  letI : IsIntegral V := ChowCycleGroups.reducedClosureIntegral x.val
  letI : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian j
  letI : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace (j ≫ p)
  letI : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace (i ≫ p)
  have hk : j.ker = i.ker := by
    rw [ChowCycleGroups.closedIntegralKernel i]
    exact (reducedClosureIdeal x.val).ker_subschemeι
  let g := IsClosedImmersion.lift j i hk.le
  have hg : g ≫ j = i := IsClosedImmersion.lift_fac _ _ _
  letI : IsIso g := IsClosedImmersion.isIso_lift _ _ hk
  have hd : topologicalKrullDim Z = topologicalKrullDim V := by
    have hgen := pointDim_closed g (genericPoint Z)
    rw [generic_image g, pointDim_generic, pointDim_generic] at hgen
    exact hgen.symm
  have hdim : HasDimension (topologicalKrullDim Z) ((r - 1) + 1) := by
    rw [sub_add_cancel, ← pointDim_generic, ← pointDim_closed i]
    exact h
  have hdim' : HasDimension (topologicalKrullDim V) ((r - 1) + 1) := hd ▸ hdim
  let L' := LineBundles.pullbackLineBundle j L
  obtain ⟨s'⟩ := rationalSectionExists_conditional L'
  obtain ⟨D', hD', _⟩ := sectionDivisorExists_conditional L' s'
  obtain ⟨B, hB, _⟩ := divisorCycleExists_conditional D'
  obtain ⟨t, ht⟩ := sectionDivisor_pullback g hD'
  let e : (Scheme.Modules.pullback g).obj L'.val ≅ (Scheme.Modules.pullback i).obj L.val :=
    (Scheme.Modules.pullbackComp g j).app L.val ≪≫ (Scheme.Modules.pullbackCongr hg).app L.val
  obtain ⟨t', ht'⟩ := sectionDivisor_iso e ht
  let T := CartierAndWeilDivisors.pullbackCartier g D'
  obtain ⟨C, hT, _⟩ := divisorCycleExists_conditional T
  have hIso : principalImage (r - 1) i C = principalImage (r - 1) j B := by
    rw [principalImage_eq_properPush p i _ hdim C, principalImage_eq_properPush p j _ hdim' B,
      ← properPush_congr hg, ProperPushforwardOnChow.properPushComp p g j,
      AddMonoidHom.comp_apply, properPush_cutWeil (j ≫ p) g _ hdim C,
      push_pulledCartier_eq_degree (j ≫ p) g hd D' C B hT hB]
    letI := (genericStalkMap g).hom.toAlgebra
    have h1 : Module.finrank V.functionField Z.functionField = 1 :=
      (residueDegree_generic g).symm.trans (residueDegree_preimmersion g _)
    rw [h1, Nat.cast_one, one_zsmul]
  change chernOnCycles L r (Finsupp.single x 1) = cycleClass (r - 1) (principalImage (r - 1) i A)
  rw [chernOnCycles_single L r x s' D' B hD' hB, ← hIso]
  exact generatorClass_eq i _ hdim (LineBundles.pullbackLineBundle i L)
    t' s T D C A ht' hD hT hA

theorem chernOnCyclesExists_conditional : chernOnCyclesExistsType.{u} := by
  intro k _ X p _ _ L r
  let := _root_.SchemeFoundations.Specs.ProperPushforwardOnChow.noetherianOfFiniteType p
  have hC : IsChernOnCycles L r (chernOnCycles L r) := chernOnCycles_correct p L r
  exact ⟨chernOnCycles L r, hC, fun _ h ↦ chernOnCycles_unique L r h hC⟩

open private componentPrincipalCycle principalComponentComparison_of_lengthComparison
  componentLengthComparison flatPull_apply principalImage_apply principalImage_zero_off_range
  reducedComponentDominant componentDimension from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FlatPullbackPrincipalDescent
open private genericPointsIn_range from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierFlatModuleCycles
open private pushforwardStalkEquiv unitStalkEquiv from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierRestrictionStalks
open private closedCycle_iso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierRestrictionOfCycles

open CategoryTheory.Limits
open _root_.Specs.SchemeFoundations.CartierRestrictionOfCycles (noetherianSource)

private def pulledComponentCycle {W Z : Scheme.{u}} [IsNoetherian X] [IsIntegral Z]
    (j : W ⟶ X) [IsClosedImmersion j] (q : W ⟶ Z) [Flat q] (r : ℤ)
    (D : CartierDiv Z) (w : genericPoints W) : Cycles X r := by
  let g := reducedClosureι w.val ≫ q
  let c := reducedClosureι w.val ≫ j
  letI := ChowCycleGroups.reducedClosureIntegral w.val
  letI := reducedComponentDominant q w.val w.property
  letI := LocallyOfFiniteType.isLocallyNoetherian c
  exact principalImage r c (divisorCycleExists_conditional (CartierAndWeilDivisors.pullbackCartier g D)).exists.choose

private theorem flatPullCartier_formula {k : Type u} [Field k] {Z : Scheme.{u}}
    (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (f : X ⟶ Y) [Flat f] [LocallyOfFiniteType f] [QuasiCompact f]
    (e : ℕ) (he : PureRelativeDimension f e)
    (i : Z ⟶ Y) [IsClosedImmersion i] [IsIntegral Z]
    (r : ℤ) (hd : HasDimension (topologicalKrullDim Z) (r + 1))
    (D : CartierDiv Z) (A : WeilDiv Z)
    (hA : let := noetherianSource p
      let := LocallyOfFiniteType.isLocallyNoetherian i
      IsDivisorCycle D A)
    (s : Finset (genericPoints (Limits.pullback f i : Scheme.{u}))) (hs : ∀ w, w ∈ s) :
    let := noetherianSource p
    let := noetherianSource f
    flatPull f r e he (principalImage r i A) =
      ∑ w ∈ s, ((Module.length ((Limits.pullback f i).presheaf.stalk w.val)
        ((Limits.pullback f i).presheaf.stalk w.val)).toNat : ℤ) •
        pulledComponentCycle (pullback.fst f i) (pullback.snd f i) (r + (e : ℤ)) D w := by
  classical
  let := noetherianSource p
  let := noetherianSource f
  let := LocallyOfFiniteType.isLocallyNoetherian i
  let W := Limits.pullback f i
  let j : W ⟶ X := pullback.fst f i
  let q : W ⟶ Z := pullback.snd f i
  have hsq : j ≫ f = q ≫ i := pullback.condition
  apply Finsupp.ext
  intro x
  by_cases hx : x.val ∈ Set.range j
  · obtain ⟨w, hw⟩ := hx
    have hxz : f x.val = i (q w) := by
      rw [← hw]
      exact congrArg (fun m : W ⟶ Y ↦ m w) hsq
    obtain ⟨U, hU, a, ha⟩ := CartierAndWeilDivisors.exists_equation D (q w)
    let B := CartierAndWeilDivisors.principalWeil Z (Additive.ofMul a)
    have hcompare := DFunLike.congr_fun
      (principalComponentComparison_of_lengthComparison componentLengthComparison
        p f e he i r hd a s hs) x
    have hleft : flatPull f r e he (principalImage r i A) x =
        flatPull f r e he (principalImage r i B) x := by
      rw [flatPull_apply, flatPull_apply]
      split_ifs with h
      · have h' : HasDimension (pointDim (i (q w))) r := hxz ▸ h
        have hsub : (⟨f x.val, h⟩ : CyclePoint Y r) = ⟨i (q w), h'⟩ := Subtype.ext hxz
        rw [hsub, principalImage_apply, principalImage_apply, weilCoefficient, hA (q w) U hU a ha]
        rfl
      · rfl
    rw [hleft, hcompare]
    simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply]
    apply Finset.sum_congr rfl
    intro y _
    congr 1
    let c := reducedClosureι y.val ≫ j
    let g := reducedClosureι y.val ≫ q
    letI := ChowCycleGroups.reducedClosureIntegral y.val
    letI := reducedComponentDominant q y.val y.property
    letI := LocallyOfFiniteType.isLocallyNoetherian c
    let b := Units.map (functionFieldPullback g).toMonoidHom a
    let B' := CartierAndWeilDivisors.principalWeil _ (Additive.ofMul b)
    let A' := (divisorCycleExists_conditional (CartierAndWeilDivisors.pullbackCartier g D)).exists.choose
    change principalImage _ c B' x = principalImage _ c A' x
    by_cases hx' : x.val ∈ Set.range c
    · obtain ⟨z, hz⟩ := hx'
      have hwz : reducedClosureι y.val z = w :=
        j.isClosedEmbedding.injective (hz.trans hw.symm)
      have hsub : x = ⟨c z, hz.symm ▸ x.property⟩ := Subtype.ext hz.symm
      rw [hsub, principalImage_apply, principalImage_apply]
      symm
      exact (divisorCycleExists_conditional (CartierAndWeilDivisors.pullbackCartier g D)).exists.choose_spec
        z (g ⁻¹ᵁ U) (show g z ∈ U from by simpa only [g, Scheme.Hom.comp_apply, hwz] using hU) b
        (CartierAndWeilDivisors.pullbackCartier_equation g D U a ha)
    · rw [principalImage_zero_off_range _ _ _ x hx', principalImage_zero_off_range _ _ _ x hx']
  · have hx' : f x.val ∉ Set.range i := by
      intro hf
      apply hx
      change x.val ∈ Set.range (pullback.fst f i)
      rwa [Scheme.Pullback.range_fst]
    have hz : flatPull f r e he (principalImage r i A) x = 0 := by
      rw [flatPull_apply]
      split_ifs with h
      · rw [principalImage_zero_off_range i r A ⟨f x.val, h⟩ hx', zero_mul]
      · rfl
    rw [hz]
    symm
    simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply]
    apply Finset.sum_eq_zero
    intro y _
    unfold pulledComponentCycle
    rw [principalImage_zero_off_range]
    · simp
    · rintro ⟨z, hz⟩
      exact hx ⟨reducedClosureι y.val z, hz⟩

private theorem closedCycle_components {W : Scheme.{u}} [IsNoetherian X]
    (j : W ⟶ X) [IsClosedImmersion j] (r : ℤ)
    (d : ∀ w : genericPoints W, HasDimension (pointDim (j w.val)) r)
    (s : Finset (genericPoints W)) (hs : ∀ w, w ∈ s) :
    closedCycle r j = ∑ w ∈ s, ((Module.length (W.presheaf.stalk w.val)
      (W.presheaf.stalk w.val)).toNat : ℤ) • Finsupp.single ⟨j w.val, d w⟩ 1 := by
  classical
  apply Finsupp.ext
  intro x
  change (if x.val ∈ genericPointsIn (closure (moduleSupport (closedModule j))) then
    ((Module.length _ (ChowCycleSpecs.ModuleStalk (closedModule j) x.val)).toNat : ℤ) else 0) = _
  rw [ChowCycleGroups.closedModuleSupport, j.isClosedEmbedding.isClosed_range.closure_eq,
    genericPointsIn_range]
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply]
  by_cases hx : x.val ∈ j '' genericPoints W
  · obtain ⟨w, hw, he⟩ := hx
    let z : genericPoints W := ⟨w, hw⟩
    have hz : x = ⟨j w, d z⟩ := Subtype.ext he.symm
    rw [hz, ite_eq_left (Set.mem_image_of_mem j hw), Finset.sum_eq_single z]
    · rw [Finsupp.single_eq_same, smul_eq_mul, mul_one]
      let R := X.presheaf.stalk (j w)
      let S := W.presheaf.stalk w
      let F : W.Modules := SheafOfModules.unit W.ringCatSheaf
      letI : Algebra R S := (j.stalkMap w).hom.toAlgebra
      letI : Module R (ChowCycleSpecs.ModuleStalk F w) :=
        Module.compHom (ChowCycleSpecs.ModuleStalk F w) (algebraMap R S)
      letI : IsScalarTower R S (ChowCycleSpecs.ModuleStalk F w) :=
        IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
      let E := pushforwardStalkEquiv j F w
      let G₀ : ChowCycleSpecs.ModuleStalk F w ≃ₗ[S] S := unitStalkEquiv w
      let G := G₀.restrictScalars R
      exact congrArg (fun a : ℕ∞ ↦ (a.toNat : ℤ))
        ((E.trans G).length_eq.trans (Module.length_eq_of_surjective (j.stalkMap_surjective w)))
    · intro v _ hv
      have hne : (⟨j v.val, d v⟩ : CyclePoint X r) ≠ ⟨j w, d z⟩ :=
        fun h ↦ hv (Subtype.ext (j.isClosedEmbedding.injective (congrArg Subtype.val h)))
      rw [Finsupp.single_eq_of_ne hne.symm, smul_zero]
    · exact fun h ↦ (h (hs z)).elim
  · rw [ite_eq_right hx]
    symm
    apply Finset.sum_eq_zero
    intro w _
    have hne : x ≠ (⟨j w.val, d w⟩ : CyclePoint X r) :=
      fun h ↦ hx ⟨w.val, w.property, (congrArg Subtype.val h).symm⟩
    rw [Finsupp.single_eq_of_ne hne, smul_zero]


private def chowDegreeCongr [IsNoetherian X] {r s : ℤ} (h : r = s) : Chow X r ≃+ Chow X s := by
  subst s
  exact AddEquiv.refl _

private theorem chowDegreeCongr_apply [IsNoetherian X] {r s : ℤ} (h : r = s) (a : Chow X r) :
    chowDegreeCongr h a = cast (congrArg (Chow X) h) a := by
  subst s
  rfl

private theorem chowDegreeCongr_principalImage [IsNoetherian X] {Z : Scheme.{u}}
    (i : Z ⟶ X) [IsClosedImmersion i] {r s : ℤ} (h : r = s) (D : WeilDiv Z) :
    chowDegreeCongr h (cycleClass r (principalImage r i D)) =
      cycleClass s (principalImage s i D) := by
  subst s
  rfl

private theorem quotientPull_cycleClass [IsNoetherian X] [IsNoetherian Y] {f : X ⟶ Y}
    [Flat f] (r : ℤ) (e : ℕ) (he : PureRelativeDimension f e)
    (h : _root_.Specs.SchemeFoundations.FlatPullbackOnChow.PreservesRelations f r e he)
    (a : Cycles Y r) :
    _root_.Specs.SchemeFoundations.FlatPullbackOnChow.quotientPull f r e he h (cycleClass r a) =
      cycleClass (r + (e : ℤ)) (flatPull f r e he a) := rfl

open _root_.Specs.SchemeFoundations.FlatPullbackOnChow (quotientPull) in
theorem flatCompatibility_conditional : flatCompatibilityType.{u} := by
  classical
  intro k _ X Y p _ _ f _ _ _ e he L M ⟨iso⟩ r C E hr hs hC hE
  let := noetherianSource p
  let := noetherianSource f
  let t := r + (e : ℤ) - 1
  let hdg : (r - 1) + (e : ℤ) = t := by omega
  let F := E.comp (quotientPull f r e he hr)
  let G := (chowDegreeCongr hdg).toAddMonoidHom.comp ((quotientPull f (r - 1) e he hs).comp C)
  suffices h : F = G by
    intro a
    change F a = _
    rw [h]
    exact chowDegreeCongr_apply hdg _
  apply chowHom_ext
  intro y
  change E (quotientPull f r e he hr (cycleClass r (Finsupp.single y 1))) =
    chowDegreeCongr hdg (quotientPull f (r - 1) e he hs (C (cycleClass r (Finsupp.single y 1))))
  let Z := reducedClosure y.val
  let i : Z ⟶ Y := reducedClosureι y.val
  let W := Limits.pullback f i
  let j : W ⟶ X := pullback.fst f i
  let q : W ⟶ Z := pullback.snd f i
  let := ChowCycleGroups.reducedClosureIntegral y.val
  let := LocallyOfFiniteType.isLocallyNoetherian i
  let := noetherianSource j
  have hfin := genericPoints.finite (α := W) NoetherianSpace.finite_irreducibleComponents
  letI : Fintype (genericPoints W) := hfin.fintype
  have hq := FlatCycleFunctoriality.pureRelativeDimension_of_preimmersion_baseChange
    (IsPullback.of_hasPullback f i) e he
  have hsq : j ≫ f = q ≫ i := pullback.condition
  have hdim : HasDimension (topologicalKrullDim Z) (r - 1 + 1) := by
    rw [sub_add_cancel, ChowCycleGroups.reducedClosureDimension]
    exact y.property
  have d (w : genericPoints W) : HasDimension (pointDim (j w.val)) (r + (e : ℤ)) := by
    rw [pointDim_closed j]
    simpa only [hdg, show t + 1 = r + (e : ℤ) by dsimp [t]; omega] using
      componentDimension (i ≫ p) q e hq (r - 1) hdim w
  have hgen : i (genericPoint Z) = y.val := reducedClosure_genericImage y.val
  have hgdim : HasDimension (pointDim (i (genericPoint Z))) r := hgen.symm ▸ y.property
  have hy : (⟨i (genericPoint Z), hgdim⟩ : CyclePoint Y r) = y := Subtype.ext hgen
  let N := LineBundles.pullbackLineBundle i L
  obtain ⟨s⟩ := rationalSectionExists_conditional N
  obtain ⟨D, hD, _⟩ := sectionDivisorExists_conditional N s
  obtain ⟨A, hA, _⟩ := divisorCycleExists_conditional D
  have hc : C (cycleClass r (Finsupp.single y 1)) = cycleClass (r - 1) (principalImage (r - 1) i A) := by
    exact (congrArg (fun x ↦ C (cycleClass r (Finsupp.single x 1))) hy.symm).trans
      (hC i hgdim s D A hD hA)
  have hpull : flatPull f r e he (Finsupp.single y 1) = closedCycle (r + (e : ℤ)) j := by
    rw [ChowCycleGroups.flatPullSingle]
    exact closedCycle_iso j _ ((reducedClosureIdeal y.val).comapIso f)
      ((reducedClosureIdeal y.val).comapIso_hom_fst f) _
  rw [hc, quotientPull_cycleClass, quotientPull_cycleClass, hpull, closedCycle_components j _ d Finset.univ
    (fun w ↦ Finset.mem_univ w), flatPullCartier_formula p f e he i (r - 1) hdim D A hA Finset.univ
    (fun w ↦ Finset.mem_univ w)]
  simp only [map_sum, map_zsmul]
  apply Finset.sum_congr rfl
  intro w _
  congr 1
  let T := reducedClosure w.val
  let c : T ⟶ X := reducedClosureι w.val ≫ j
  let g : T ⟶ Z := reducedClosureι w.val ≫ q
  let := ChowCycleGroups.reducedClosureIntegral w.val
  let := reducedComponentDominant q w.val w.property
  let := LocallyOfFiniteType.isLocallyNoetherian c
  have hg : g ≫ i = c ≫ f := by simp only [g, c, Category.assoc, hsq]
  let eq : (Scheme.Modules.pullback g).obj N.val ≅ (Scheme.Modules.pullback c).obj M.val :=
    (Scheme.Modules.pullbackComp g i).app L.val ≪≫
      (Scheme.Modules.pullbackCongr hg).app L.val ≪≫
      (Scheme.Modules.pullbackComp c f).symm.app L.val ≪≫ (Scheme.Modules.pullback c).mapIso iso.symm
  obtain ⟨v, hv⟩ := sectionDivisor_pullback g hD
  obtain ⟨v', hv'⟩ := sectionDivisor_iso eq hv
  let D' := CartierAndWeilDivisors.pullbackCartier g D
  let A' := (divisorCycleExists_conditional D').exists.choose
  have hj : c (genericPoint T) = j w.val := by
    rw [Scheme.Hom.comp_apply, reducedClosure_genericImage w.val]
  have hp : HasDimension (pointDim (c (genericPoint T))) (r + (e : ℤ)) := hj.symm ▸ d w
  have hw : (⟨j w.val, d w⟩ : CyclePoint X (r + (e : ℤ))) =
      ⟨c (genericPoint T), hp⟩ := Subtype.ext hj.symm
  rw [hw]
  change E.comp (cycleClass _) (Finsupp.single ⟨c (genericPoint T), hp⟩ 1) =
    chowDegreeCongr hdg (cycleClass _ (principalImage _ c A'))
  rw [hE c hp v' D' A' hv' (divisorCycleExists_conditional D').exists.choose_spec]
  exact (chowDegreeCongr_principalImage c hdg A').symm


open _root_.SchemeFoundations.Specs.ProperPushforwardOnChow
  (LiftsProperPush noetherianOfFiniteType)

/-- It suffices to kill the principal cycles on integral schemes before
pushing them into the ambient scheme. -/
theorem chernPreservesRelations_of_integralPrincipal
    (h : ∀ {k : Type u} [Field k] {Z : Scheme.{u}} [IsIntegral Z]
      (p : Z ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p],
      let := noetherianOfFiniteType p
      ∀ (r : ℤ), HasDimension (topologicalKrullDim Z) (r + 1) →
      ∀ (L : LineBundle Z) (a : Z.functionFieldˣ),
        chernOnCycles L r
          (cutCycle r (CartierAndWeilDivisors.principalWeil Z (Additive.ofMul a)).val) = 0) :
    chernPreservesRelationsType.{u} := by
  classical
  intro k _ X p _ _ L r C hC
  let := noetherianOfFiniteType p
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨Z, i, hi, hz, hd, D, ⟨a, hDa⟩, rfl⟩
  let := noetherianOfFiniteType (i ≫ p)
  let M := LineBundles.pullbackLineBundle i L
  obtain ⟨F, hF, _⟩ := ProperPushforwardOnChow.chowPushExists p i (r - 1)
  have heq : D = CartierAndWeilDivisors.principalWeil Z (Additive.ofMul a) := by
    apply Subtype.ext
    ext z
    exact hDa z
  have hf := properCycleProjection_conditional p i L M ⟨Iso.refl _⟩ r C (chernOnCycles M r) F
    hC (chernOnCycles_correct (i ≫ p) M r) hF
  change C (principalImage r i D) = 0
  rw [principalImage_eq_properPush p i r hd D]
  change (C.comp (properPush i r)) (cutCycle r D.val) = 0
  rw [← hf]
  change F (chernOnCycles M r (cutCycle r D.val)) = 0
  rw [heq, h (i ≫ p) r hd M a, map_zero]


open _root_.Specs.SchemeFoundations.IntegralSchemeNormalization (normalization fromNormalization)
open private dimension_normalization pushPrincipalNormalization from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperPushforwardOnChow

/-- Reduction of first Chern descent to principal divisors on normal integral
schemes, using the actual finite normalization and the proper projection formula. -/
theorem chernPreservesRelations_of_normalPrincipal
    (h : ∀ {k : Type u} [Field k] {Z : Scheme.{u}} [IsIntegral Z] (_ : Z.IsNormal)
      (p : Z ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p],
      let := noetherianOfFiniteType p
      ∀ (r : ℤ), HasDimension (topologicalKrullDim Z) (r + 1) →
      ∀ (L : LineBundle Z) (a : Z.functionFieldˣ),
        chernOnCycles L r
          (cutCycle r (CartierAndWeilDivisors.principalWeil Z (Additive.ofMul a)).val) = 0) :
    chernPreservesRelationsType.{u} := by
  apply chernPreservesRelations_of_integralPrincipal
  intro k _ Z _ p _ _ _ r hd L a
  let := noetherianOfFiniteType p
  let N := normalization Z
  let ν := fromNormalization Z
  obtain ⟨hN, hI, hF, hS, _, _⟩ := FiniteNormalizationTheorem.finiteNormalization k Z p
  letI : N.IsNormal := hN
  letI : IsIntegral N := hI
  letI : IsFinite ν := hF
  letI : IsDominant ν := ⟨hS.denseRange⟩
  let := noetherianOfFiniteType (ν ≫ p)
  have hd' := dimension_normalization Z p
  have hdim : HasDimension (topologicalKrullDim N) (r + 1) := hd'.symm ▸ hd
  let M := LineBundles.pullbackLineBundle ν L
  let b := Units.map (genericStalkMap ν).hom.toMonoidHom a
  let D := CartierAndWeilDivisors.principalWeil Z (Additive.ofMul a)
  let E := CartierAndWeilDivisors.principalWeil N (Additive.ofMul b)
  have hnorm : AlgebraicCycle.map ν pointDim pointDim E.val = D.val := by
    ext z
    exact pushPrincipalNormalization p hd' a E (fun _ ↦ rfl) z
  have hp : properPush ν r (cutCycle r E.val) = cutCycle r D.val :=
    (properPush_cutWeil p ν r hdim E).trans (congrArg (cutCycle r) hnorm)
  obtain ⟨F, hF, _⟩ := ProperPushforwardOnChow.chowPushExists p ν (r - 1)
  have hproj := properCycleProjection_conditional p ν L M ⟨Iso.refl _⟩ r (chernOnCycles L r)
    (chernOnCycles M r) F (chernOnCycles_correct p L r)
    (chernOnCycles_correct (ν ≫ p) M r) hF
  change chernOnCycles L r (cutCycle r D.val) = 0
  rw [← hp]
  change (chernOnCycles L r).comp (properPush ν r) (cutCycle r E.val) = 0
  rw [← hproj]
  change F (chernOnCycles M r (cutCycle r E.val)) = 0
  rw [h hN (ν ≫ p) r hdim M b, map_zero]


open private order_eq_zero_of_localUnit from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierRestrictionOfCycles

section TameResidue

variable [IsIntegral X] [IsLocallyNoetherian X]

private def orderOnUnits (x : X) : X.functionFieldˣ →* Multiplicative ℤ where
  toFun a := Multiplicative.ofAdd (Scheme.ord a.val x)
  map_one' := by
    change Scheme.ord (1 : X.functionField) x = 0
    have h := Scheme.ord_mul (x := x) (one_ne_zero : (1 : X.functionField) ≠ 0) one_ne_zero
    rw [one_mul] at h
    omega
  map_mul' a b := Scheme.ord_mul a.ne_zero b.ne_zero

attribute [local instance] specializationOrder in
private theorem dvr_at_codimOne (hX : X.IsNormal) (x : X) (hx : Order.coheight x = 1) :
    IsDiscreteValuationRing (X.presheaf.stalk x) := by
  let R := X.presheaf.stalk x
  have hd : ringKrullDim R = 1 := by rw [ringKrullDim_stalk_eq_coheight, hx]; rfl
  letI : IsIntegrallyClosed R := (hX x).2
  letI : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr hd.le
  letI : Ring.DimensionLEOne R :=
    ⟨fun hP hP' ↦ Ring.krullDimLE_one_iff_of_noZeroDivisors.mp inferInstance _ hP hP'⟩
  letI : IsDedekindRing R := ⟨⟩
  have hfield : ¬IsField R := fun h ↦ zero_ne_one ((ringKrullDim_eq_zero_of_isField h).symm.trans hd)
  exact ((IsDiscreteValuationRing.TFAE R hfield).out 3 1).mp (inferInstance : IsDedekindDomain R)

attribute [local instance] specializationOrder in
private theorem memLocalUnits_of_order_zero (hX : X.IsNormal) (x : X)
    (hx : Order.coheight x = 1) (a : X.functionFieldˣ) (ha : Scheme.ord a.val x = 0) :
    a ∈ localUnits X x := by
  let R := X.presheaf.stalk x
  letI : IsDiscreteValuationRing R := dvr_at_codimOne hX x hx
  have hv : (IsDiscreteValuationRing.maximalIdeal R).valuation X.functionField a.val = 1 := by
    have hh := (Scheme.ord_eq_iff hx a.ne_zero).mp ha
    rw [CartierAndWeilDivisors.normalizedOrder X x hx] at hh
    exact inv_eq_one.mp hh
  have hk : a.val ∈ MonoidHom.mker ((IsDiscreteValuationRing.maximalIdeal R).valuation X.functionField) := hv
  rw [IsDiscreteValuationRing.mker_valuation_eq_isUnitSubmonoid] at hk
  obtain ⟨b, hb, he⟩ := hk
  change IsUnit b at hb
  refine ⟨hb.unit, Units.ext ?_⟩
  change algebraMap R X.functionField hb.unit.val = a.val
  rw [IsUnit.unit_spec]
  exact he

/-- The sign of the usual tame symbol has zero divisor, so only this unit
fraction is needed when applying the next divisor map. -/
private def tameFraction (x : X) (a b : X.functionFieldˣ) : X.functionFieldˣ :=
  a ^ Scheme.ord b.val x * b ^ (-Scheme.ord a.val x)

private theorem tameFraction_order (x : X) (a b : X.functionFieldˣ) :
    Scheme.ord (tameFraction x a b).val x = 0 := by
  have h := (orderOnUnits x).map_mul (a ^ Scheme.ord b.val x) (b ^ (-Scheme.ord a.val x))
  rw [map_zpow, map_zpow] at h
  change Scheme.ord (tameFraction x a b).val x =
    Scheme.ord b.val x * Scheme.ord a.val x +
      -Scheme.ord a.val x * Scheme.ord b.val x at h
  rw [h]
  ring

private theorem tameFraction_mul_left (x : X) (a a' b : X.functionFieldˣ) :
    tameFraction x (a * a') b = tameFraction x a b * tameFraction x a' b := by
  unfold tameFraction
  rw [Units.val_mul, Scheme.ord_mul a.ne_zero a'.ne_zero, mul_zpow, neg_add, zpow_add]
  ac_rfl

private theorem tameFraction_mul_right (x : X) (a b b' : X.functionFieldˣ) :
    tameFraction x a (b * b') = tameFraction x a b * tameFraction x a b' := by
  unfold tameFraction
  rw [Units.val_mul, Scheme.ord_mul b.ne_zero b'.ne_zero, zpow_add, mul_zpow]
  simp only [mul_left_comm, mul_assoc]

attribute [local instance] specializationOrder in
/-- The unit fraction of order zero, reduced in the residue field at a normal
codimension-one point. -/
private def unsignedTameSymbol (hX : X.IsNormal) (x : X) (hx : Order.coheight x = 1)
    (a b : X.functionFieldˣ) : (X.residueField x)ˣ :=
  Units.map (X.residue x).hom.toMonoidHom
    (memLocalUnits_of_order_zero hX x hx (tameFraction x a b) (tameFraction_order x a b)).choose

attribute [local instance] specializationOrder in
private theorem unsignedTameSymbol_eq (hX : X.IsNormal) (x : X) (hx : Order.coheight x = 1)
    (a b : X.functionFieldˣ) (u : (X.presheaf.stalk x)ˣ)
    (hu : Units.map (algebraMap (X.presheaf.stalk x) X.functionField).toMonoidHom u =
      tameFraction x a b) :
    unsignedTameSymbol hX x hx a b = Units.map (X.residue x).hom.toMonoidHom u := by
  unfold unsignedTameSymbol
  congr 1
  apply Units.ext
  apply IsFractionRing.injective (X.presheaf.stalk x) X.functionField
  exact congrArg Units.val
    ((memLocalUnits_of_order_zero hX x hx (tameFraction x a b)
      (tameFraction_order x a b)).choose_spec.trans hu.symm)

attribute [local instance] specializationOrder in
private theorem unsignedTameSymbol_mul_left (hX : X.IsNormal) (x : X) (hx : Order.coheight x = 1)
    (a a' b : X.functionFieldˣ) :
    unsignedTameSymbol hX x hx (a * a') b =
      unsignedTameSymbol hX x hx a b * unsignedTameSymbol hX x hx a' b := by
  let u := (memLocalUnits_of_order_zero hX x hx (tameFraction x a b) (tameFraction_order x a b)).choose
  let v := (memLocalUnits_of_order_zero hX x hx (tameFraction x a' b) (tameFraction_order x a' b)).choose
  have hu := (memLocalUnits_of_order_zero hX x hx (tameFraction x a b) (tameFraction_order x a b)).choose_spec
  have hv := (memLocalUnits_of_order_zero hX x hx (tameFraction x a' b) (tameFraction_order x a' b)).choose_spec
  have he : Units.map (algebraMap (X.presheaf.stalk x) X.functionField).toMonoidHom (u * v) =
      tameFraction x (a * a') b := by
    rw [map_mul, show Units.map _ u = _ from hu, show Units.map _ v = _ from hv,
      tameFraction_mul_left]
  rw [unsignedTameSymbol_eq hX x hx (a * a') b (u * v) he,
    unsignedTameSymbol_eq hX x hx a b u hu, unsignedTameSymbol_eq hX x hx a' b v hv, map_mul]

attribute [local instance] specializationOrder in
private theorem unsignedTameSymbol_mul_right (hX : X.IsNormal) (x : X) (hx : Order.coheight x = 1)
    (a b b' : X.functionFieldˣ) :
    unsignedTameSymbol hX x hx a (b * b') =
      unsignedTameSymbol hX x hx a b * unsignedTameSymbol hX x hx a b' := by
  let u := (memLocalUnits_of_order_zero hX x hx (tameFraction x a b) (tameFraction_order x a b)).choose
  let v := (memLocalUnits_of_order_zero hX x hx (tameFraction x a b') (tameFraction_order x a b')).choose
  have hu := (memLocalUnits_of_order_zero hX x hx (tameFraction x a b) (tameFraction_order x a b)).choose_spec
  have hv := (memLocalUnits_of_order_zero hX x hx (tameFraction x a b') (tameFraction_order x a b')).choose_spec
  have he : Units.map (algebraMap (X.presheaf.stalk x) X.functionField).toMonoidHom (u * v) =
      tameFraction x a (b * b') := by
    rw [map_mul, show Units.map _ u = _ from hu, show Units.map _ v = _ from hv,
      tameFraction_mul_right]
  rw [unsignedTameSymbol_eq hX x hx a (b * b') (u * v) he,
    unsignedTameSymbol_eq hX x hx a b u hu, unsignedTameSymbol_eq hX x hx a b' v hv, map_mul]

attribute [local instance] specializationOrder in
private theorem unsignedTameSymbol_localUnit_right (hX : X.IsNormal) (x : X) (hx : Order.coheight x = 1)
    (a : X.functionFieldˣ) (v : (X.presheaf.stalk x)ˣ) :
    unsignedTameSymbol hX x hx a (Units.map
      (algebraMap (X.presheaf.stalk x) X.functionField).toMonoidHom v) =
      (Units.map (X.residue x).hom.toMonoidHom v) ^ (-Scheme.ord a.val x) := by
  let ψ := Units.map (algebraMap (X.presheaf.stalk x) X.functionField).toMonoidHom
  let b := ψ v
  have hb : Scheme.ord b.val x = 0 := order_eq_zero_of_localUnit x b ⟨v, rfl⟩
  have he : ψ (v ^ (-Scheme.ord a.val x)) = tameFraction x a b := by
    unfold tameFraction
    rw [hb, zpow_zero, one_mul, map_zpow]
  rw [unsignedTameSymbol_eq hX x hx a b _ he, map_zpow]


end TameResidue


private theorem sectionDivisor_hasEquation [IsIntegral X] {M : X.Modules}
    {s : RationalSection M} {D : CartierDiv X} (hD : IsSectionDivisor s D)
    {U : X.Opens} (hη : genericPoint X ∈ U) (t : Section M U)
    (ht : IsIso (sectionMap t)) (a : X.functionFieldˣ)
    (ha : s.val = (a : X.functionField) • germ (genericPoint X) hη t) :
    HasEquation D U a := by
  intro x
  obtain ⟨V, hx, hη', v, hv, b, hb, hDb⟩ := hD x.val
  exact (hDb ⟨x.val, hx⟩).trans
    (frameEquationClass_eq hx x.property hη' hη v t hv ht b a (hb.symm.trans ha))

private theorem trivialSectionDivisor (Z : Scheme.{u}) [IsIntegral Z] :
    ∃ s : RationalSection (LineBundleSpecs.unit Z), IsSectionDivisor s 0 := by
  let U : Z.Opens := ⊤
  let t : Section (LineBundleSpecs.unit Z) U := (1 : Γ(Z, U))
  have ht : IsIso (sectionMap t) := by
    apply (isIso_sectionMap_iff _).mpr
    intro V h
    change Function.Bijective (fun a : Γ(Z, V) ↦
      a * Z.presheaf.map (homOfLE h).op (1 : Γ(Z, U)))
    simp only [map_one, mul_one]
    exact ⟨fun _ _ h ↦ h, fun a ↦ ⟨a, rfl⟩⟩
  have hη : genericPoint Z ∈ U := trivial
  let e := frameStalkEquiv t ht (genericPoint Z) hη
  let s : RationalSection (LineBundleSpecs.unit Z) :=
    ⟨e 1, fun h ↦ one_ne_zero (e.injective (h.trans e.map_zero.symm))⟩
  refine ⟨s, fun x ↦ ⟨U, trivial, hη, t, ht, 1, rfl, ?_⟩⟩
  intro y
  change 1 = equationClass y.val 1
  exact (map_one (equationClass y.val)).symm

private theorem principalImage_zero [CompactSpace X] (i : Z ⟶ X) [IsClosedImmersion i] (r : ℤ) :
    principalImage r i 0 = 0 := by
  have h := principalImage_add i r 0 0
  rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

/-- The trivial invertible sheaf gives the zero operation on cycles. -/
theorem trivialChernOnCycles {k : Type u} [Field k] (p : X ⟶ Spec (.of k))
    [LocallyOfFiniteType p] [QuasiCompact p] (r : ℤ) :
    let := noetherianOfFiniteType p
    chernOnCycles (LineBundles.trivialLineBundle X) r = 0 := by
  let := noetherianOfFiniteType p
  apply cyclesHom_ext
  intro x
  let Z := reducedClosure x.val
  let i : Z ⟶ X := reducedClosureι x.val
  let := ChowCycleGroups.reducedClosureIntegral x.val
  let := LocallyOfFiniteType.isLocallyNoetherian i
  obtain ⟨s, hs⟩ := trivialSectionDivisor Z
  obtain ⟨t, ht⟩ := sectionDivisor_iso (LineBundles.pullbackUnitIso i).symm hs
  have hzero : IsDivisorCycle (0 : CartierDiv Z) 0 := by
    intro z U hz a ha
    have h1 : equationClass z a = 1 := (ha ⟨z, hz⟩).symm
    exact (order_eq_zero_of_localUnit z a ((QuotientGroup.eq_one_iff a).mp h1)).symm
  rw [chernOnCycles_single (LineBundles.trivialLineBundle X) r x t 0 0 ht hzero,
    principalImage_zero, map_zero]
  rfl


open private residueFieldMap_bijective from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowCycleGroups

/-- A closed integral subscheme has the ambient residue field at its generic point. -/
private def closedGenericResidueEquiv [IsIntegral Z] (i : Z ⟶ X) [IsClosedImmersion i] :
    X.residueField (i (genericPoint Z)) ≃+* Z.functionField :=
  (RingEquiv.ofBijective (i.residueFieldMap (genericPoint Z)).hom
    (residueFieldMap_bijective i (genericPoint Z))).trans
      (RingEquiv.ofBijective (Z.residue (genericPoint Z)).hom
        ⟨(Z.residue (genericPoint Z)).hom.injective, Z.residue_surjective _⟩).symm

private theorem closedGenericResidueEquiv_apply [IsIntegral Z] (i : Z ⟶ X) [IsClosedImmersion i]
    (a : X.presheaf.stalk (i (genericPoint Z))) :
    closedGenericResidueEquiv i (X.residue _ a) = i.stalkMap (genericPoint Z) a := by
  apply (Z.residue (genericPoint Z)).hom.injective
  have h := congrArg (fun m : X.presheaf.stalk (i (genericPoint Z)) ⟶ Z.residueField (genericPoint Z) ↦
    m a) (Scheme.residue_residueFieldMap i (genericPoint Z))
  change (i.residueFieldMap (genericPoint Z)) (X.residue _ a) = _ at h
  have hh : Z.residue (genericPoint Z) (closedGenericResidueEquiv i (X.residue _ a)) =
      i.residueFieldMap (genericPoint Z) (X.residue _ a) := by
    unfold closedGenericResidueEquiv
    exact (RingEquiv.ofBijective (Z.residue (genericPoint Z)).hom
      ⟨(Z.residue (genericPoint Z)).hom.injective, Z.residue_surjective _⟩).apply_symm_apply _
  exact hh.trans h

private def frameGenericSection [IsIntegral Z] {M : X.Modules} (i : Z ⟶ X) {U : X.Opens}
    (hη : i (genericPoint Z) ∈ U) (t : Section M U) (ht : IsIso (sectionMap t)) :
    RationalSection ((Scheme.Modules.pullback i).obj M) :=
  let e := frameStalkEquiv (pullbackSection i t) (pullback_frame i t ht) (genericPoint Z) hη
  ⟨germ (genericPoint Z) hη (pullbackSection i t), by
    intro h
    have he : e 1 = 0 := by
      change (1 : Z.functionField) • germ (genericPoint Z) hη (pullbackSection i t) = 0
      rw [one_smul, h]
    exact one_ne_zero (e.injective (he.trans e.map_zero.symm))⟩

/-- A change of frame uses the same local unit for the ambient generic coefficient
and, after reduction, for the section on the closed integral subscheme. -/
private theorem frameGenericSection_change [IsIntegral X] [IsIntegral Z] {M : X.Modules}
    (i : Z ⟶ X) [IsClosedImmersion i] {U V : X.Opens}
    (hx : i (genericPoint Z) ∈ U) (hy : i (genericPoint Z) ∈ V)
    (t : Section M U) (v : Section M V) (ht : IsIso (sectionMap t)) (hv : IsIso (sectionMap v))
    (a b : X.functionFieldˣ)
    (heq : (a : X.functionField) • germ (genericPoint X) (generic_mem hx) t =
      (b : X.functionField) • germ (genericPoint X) (generic_mem hy) v) :
    ∃ c : (X.presheaf.stalk (i (genericPoint Z)))ˣ,
      a = b * Units.map (algebraMap (X.presheaf.stalk (i (genericPoint Z))) X.functionField).toMonoidHom c ∧
      (frameGenericSection i hy v hv).val =
        closedGenericResidueEquiv i (X.residue _ c.val) • (frameGenericSection i hx t ht).val := by
  let W := U ⊓ V
  have hxW : i (genericPoint Z) ∈ W := ⟨hx, hy⟩
  have hη : genericPoint X ∈ W := generic_mem hxW
  letI : Nonempty W := ⟨⟨_, hxW⟩⟩
  let u : W ⟶ U := homOfLE inf_le_left
  let w : W ⟶ V := homOfLE inf_le_right
  obtain ⟨d, hd⟩ := frameTransition (W := W) inf_le_left inf_le_right t v ht hv
  let c := Units.map (X.presheaf.germ W (i (genericPoint Z)) hxW).hom.toMonoidHom d
  let dK := Units.map (algebraMap (X.presheaf.stalk (i (genericPoint Z))) X.functionField).toMonoidHom c
  refine ⟨c, ?_, ?_⟩
  · have hvg : germ (genericPoint X) (generic_mem hy) v =
        dK.val • germ (genericPoint X) (generic_mem hx) t := by
      rw [← germ_restrict v w (genericPoint X) hη, hd, germ_smul, germ_restrict]
      exact congrArg (fun q : X.functionField ↦ q • germ (genericPoint X) (generic_mem hx) t)
        ((X.algebraMap_germ_eq_germToFunctionField hxW d.val).symm)
    rw [hvg, ← mul_smul] at heq
    exact Units.ext ((frameStalkEquiv t ht (genericPoint X) (generic_mem hx)).injective heq)
  · have hp : pullbackSection i (restrictSection w v) =
        i.app W d.val • pullbackSection i (restrictSection u t) := by
      rw [hd]
      exact Scheme.Modules.Hom.app_smul
        ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M) _ _
    change germ (genericPoint Z) hy (pullbackSection i v) =
      closedGenericResidueEquiv i (X.residue _ c.val) • germ (genericPoint Z) hx (pullbackSection i t)
    have hvg : germ (genericPoint Z) hy (pullbackSection i v) =
        germ (genericPoint Z) hxW (pullbackSection i (restrictSection w v)) :=
      (germ_restrict (pullbackSection i v) ((Opens.map i.base).map w) (genericPoint Z) hxW).symm.trans
        (congrArg (germ (genericPoint Z) hxW) (pullbackSection_res i w v).symm)
    have htg : germ (genericPoint Z) hxW (pullbackSection i (restrictSection u t)) =
        germ (genericPoint Z) hx (pullbackSection i t) :=
      (congrArg (germ (genericPoint Z) hxW) (pullbackSection_res i u t)).trans
        (germ_restrict (pullbackSection i t) ((Opens.map i.base).map u) (genericPoint Z) hxW)
    rw [hvg, hp]
    refine (germ_smul (pullbackSection i (restrictSection u t)) (i.app W d.val)
      (genericPoint Z) (show genericPoint Z ∈ i ⁻¹ᵁ W from hxW)).trans ?_
    rw [htg, closedGenericResidueEquiv_apply]
    exact congrArg (fun q : Z.functionField ↦ q • germ (genericPoint Z) hx (pullbackSection i t))
      (i.germ_stalkMap_apply W (genericPoint Z) hxW d.val).symm


attribute [local instance] specializationOrder in
private def tameImage [IsNoetherian X] [IsIntegral X] [IsIntegral Z]
    (hX : X.IsNormal) (i : Z ⟶ X) [IsClosedImmersion i]
    (hco : Order.coheight (i (genericPoint Z)) = 1) (r : ℤ) (a b : X.functionFieldˣ) :
    Cycles X r :=
  letI := LocallyOfFiniteType.isLocallyNoetherian i
  let u := Units.map (closedGenericResidueEquiv i).toMonoidHom
    (unsignedTameSymbol hX (i (genericPoint Z)) hco a b)
  principalImage r i (CartierAndWeilDivisors.principalWeil Z (Additive.ofMul u))

attribute [local instance] specializationOrder in
private theorem tameImage_apply [IsNoetherian X] [IsIntegral X] [IsIntegral Z]
    (hX : X.IsNormal) (i : Z ⟶ X) [IsClosedImmersion i]
    (hco : Order.coheight (i (genericPoint Z)) = 1) (r : ℤ) (a b : X.functionFieldˣ)
    (z : Z) (hz : HasDimension (pointDim (i z)) r) :
    let := LocallyOfFiniteType.isLocallyNoetherian i
    tameImage hX i hco r a b ⟨i z, hz⟩ =
      Scheme.ord (closedGenericResidueEquiv i
        (unsignedTameSymbol hX (i (genericPoint Z)) hco a b).val) z := by
  let := LocallyOfFiniteType.isLocallyNoetherian i
  unfold tameImage
  rw [principalImage_apply]
  rfl

private theorem order_zpow {Z : Scheme.{u}} [IsIntegral Z] [IsLocallyNoetherian Z] (x : Z)
    (a : Z.functionFieldˣ) (n : ℤ) :
    Scheme.ord (a ^ n).val x = n * Scheme.ord a.val x :=
  congrArg Multiplicative.toAdd ((orderOnUnits x).map_zpow a n)

attribute [local instance] specializationOrder in
/-- At a point of the component, the difference between the tame residues
from two local equations is the order of the frame change on that component. -/
private theorem capping_coefficient_as_tame_difference [IsNoetherian X] [IsIntegral X]
    [IsIntegral Z] (hX : X.IsNormal) (i : Z ⟶ X) [IsClosedImmersion i]
    (hco : Order.coheight (i (genericPoint Z)) = 1)
    {M : X.Modules} {U V : X.Opens}
    (hx : i (genericPoint Z) ∈ U) (hy : i (genericPoint Z) ∈ V)
    (t : Section M U) (v : Section M V)
    (ht : IsIso (sectionMap t)) (hv : IsIso (sectionMap v))
    (a b c : X.functionFieldˣ)
    (heq : (b : X.functionField) • germ (genericPoint X) (generic_mem hx) t =
      (c : X.functionField) • germ (genericPoint X) (generic_mem hy) v)
    (D : CartierDiv Z) (W : WeilDiv Z) (hD : IsSectionDivisor (frameGenericSection i hx t ht) D)
    (hW : let := LocallyOfFiniteType.isLocallyNoetherian i; IsDivisorCycle D W)
    (r : ℤ) (z : Z) (hzV : i z ∈ V) (hz : HasDimension (pointDim (i z)) r) :
    Scheme.ord a.val (i (genericPoint Z)) * principalImage r i W ⟨i z, hz⟩ =
      tameImage hX i hco r a b ⟨i z, hz⟩ - tameImage hX i hco r a c ⟨i z, hz⟩ := by
  let := LocallyOfFiniteType.isLocallyNoetherian i
  let x := i (genericPoint Z)
  obtain ⟨d, hb, hd⟩ := frameGenericSection_change i hx hy t v ht hv b c heq
  let ρ := Units.map (closedGenericResidueEquiv i).toMonoidHom
  let u := ρ (Units.map (X.residue x).hom.toMonoidHom d)
  have hv' : (frameGenericSection i hx t ht).val =
      (u⁻¹ : Z.functionFieldˣ).val • (frameGenericSection i hy v hv).val := by
    rw [hd, ← mul_smul]
    change _ = ((u⁻¹ : Z.functionFieldˣ).val * u.val) • _
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  have he : HasEquation D (i ⁻¹ᵁ V) u⁻¹ :=
    sectionDivisor_hasEquation hD hy (pullbackSection i v) (pullback_frame i v hv) u⁻¹ hv'
  have hf : principalImage r i W ⟨i z, hz⟩ = Scheme.ord (u⁻¹ : Z.functionFieldˣ).val z := by
    rw [principalImage_apply]
    exact hW z (i ⁻¹ᵁ V) hzV u⁻¹ he
  have hprod : unsignedTameSymbol hX x hco a b =
      unsignedTameSymbol hX x hco a c * (Units.map (X.residue x).hom.toMonoidHom d) ^
        (-Scheme.ord a.val x) := by
    rw [hb, unsignedTameSymbol_mul_right, unsignedTameSymbol_localUnit_right]
  rw [hf, tameImage_apply, tameImage_apply]
  change Scheme.ord a.val x * Scheme.ord (u⁻¹ : Z.functionFieldˣ).val z =
    Scheme.ord (ρ (unsignedTameSymbol hX x hco a b)).val z -
      Scheme.ord (ρ (unsignedTameSymbol hX x hco a c)).val z
  rw [hprod, map_mul, map_zpow, Units.val_mul, Scheme.ord_mul (Units.ne_zero _) (Units.ne_zero _)]
  change _ = _ + Scheme.ord (u ^ (-Scheme.ord a.val x)).val z - _
  rw [order_zpow, show (u⁻¹ : Z.functionFieldˣ) = u ^ (-1 : ℤ) by simp, order_zpow]
  ring


open private pointDim_add_coheight from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperPushforwardOnChow

attribute [local instance] specializationOrder in
private theorem codimOne_of_cyclePoint {k : Type u} [Field k] [IsIntegral X]
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    {r : ℤ} (hd : HasDimension (topologicalKrullDim X) (r + 1)) (x : CyclePoint X r) :
    Order.coheight x.val = 1 := by
  obtain ⟨d, j, hdim, hco, hadd⟩ := pointDim_add_coheight p (r + 1).toNat hd.2 x.val
  have he : (d : WithBot ℕ∞) = (r.toNat : WithBot ℕ∞) := hdim.symm.trans x.property.2
  have hn : d = r.toNat := by exact_mod_cast he
  have hr := x.property.1
  have hj : j = 1 := by omega
  simpa only [hj, Nat.cast_one] using hco

attribute [local instance] specializationOrder in
private theorem tameImage_zero [IsNoetherian X] [IsIntegral X] [IsIntegral Z]
    (hX : X.IsNormal) (i : Z ⟶ X) [IsClosedImmersion i]
    (hco : Order.coheight (i (genericPoint Z)) = 1) (r : ℤ) (a b : X.functionFieldˣ)
    (ha : Scheme.ord a.val (i (genericPoint Z)) = 0)
    (hb : Scheme.ord b.val (i (genericPoint Z)) = 0) :
    tameImage hX i hco r a b = 0 := by
  let := LocallyOfFiniteType.isLocallyNoetherian i
  have he : unsignedTameSymbol hX (i (genericPoint Z)) hco a b = 1 := by
    rw [unsignedTameSymbol_eq hX _ hco a b 1]
    · rw [map_one]
    · unfold tameFraction
      rw [ha, hb, neg_zero, zpow_zero, zpow_zero, mul_one, map_one]
  unfold tameImage
  rw [he, map_one]
  change principalImage r i (CartierAndWeilDivisors.principalWeil Z 0) = 0
  rw [map_zero, principalImage_zero]

attribute [local instance] specializationOrder in
private def tameCycle [IsNoetherian X] [IsIntegral X] (hX : X.IsNormal) {r : ℤ}
    (x : CyclePoint X r) (h : Order.coheight x.val = 1) (a b : X.functionFieldˣ) :
    Cycles X (r - 1) := by
  letI := ChowCycleGroups.reducedClosureIntegral x.val
  let i := reducedClosureι x.val
  have hi : i (genericPoint (reducedClosure x.val)) = x.val := reducedClosure_genericImage x.val
  exact tameImage hX i (hi.symm ▸ h) (r - 1) a b

attribute [local instance] specializationOrder in
private theorem tameCycle_mem [IsNoetherian X] [IsIntegral X] (hX : X.IsNormal) {r : ℤ}
    (x : CyclePoint X r) (h : Order.coheight x.val = 1) (a b : X.functionFieldˣ) :
    tameCycle hX x h a b ∈ RationalEquivalence X (r - 1) := by
  letI := ChowCycleGroups.reducedClosureIntegral x.val
  unfold tameCycle tameImage
  apply ChowCycleGroups.principalWeil_mem_rationalEquivalence
  rw [sub_add_cancel, ChowCycleGroups.reducedClosureDimension]
  exact x.property

-- Reciprocity in normal codimension-two local rings, expressed using the
-- divisors on the reduced closures of the codimension-one points.
attribute [local instance] specializationOrder in
def NormalTameReciprocity : Prop :=
  ∀ {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] (hX : X.IsNormal)
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p],
    let := noetherianOfFiniteType p
    ∀ (r : ℤ) (hd : HasDimension (topologicalKrullDim X) (r + 1))
      (a b : X.functionFieldˣ) (S : Finset (CyclePoint X r)),
      (∀ x : CyclePoint X r, (Scheme.ord a.val x.val ≠ 0 ∨ Scheme.ord b.val x.val ≠ 0) → x ∈ S) →
      ∑ x ∈ S, tameCycle hX x (codimOne_of_cyclePoint p hd x) a b = 0

private def chernFrameCycle [IsNoetherian X] (L : LineBundle X) {r : ℤ}
    (x : CyclePoint X r) {U : X.Opens} (hx : x.val ∈ U)
    (t : Section L.val U) (ht : IsIso (sectionMap t)) : Cycles X (r - 1) := by
  let Z := reducedClosure x.val
  let i := reducedClosureι x.val
  letI : IsIntegral Z := ChowCycleGroups.reducedClosureIntegral x.val
  letI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian i
  have hi : i (genericPoint Z) = x.val := reducedClosure_genericImage x.val
  let s := frameGenericSection i (hi.symm ▸ hx) t ht
  let D := (sectionDivisorExists_conditional (LineBundles.pullbackLineBundle i L) s).exists.choose
  exact principalImage (r - 1) i (divisorCycleExists_conditional D).exists.choose

private theorem class_chernFrameCycle [IsNoetherian X] (L : LineBundle X) {r : ℤ}
    (x : CyclePoint X r) {U : X.Opens} (hx : x.val ∈ U)
    (t : Section L.val U) (ht : IsIso (sectionMap t)) :
    cycleClass (r - 1) (chernFrameCycle L x hx t ht) = chernOnCycles L r (Finsupp.single x 1) := by
  let Z := reducedClosure x.val
  let i := reducedClosureι x.val
  letI : IsIntegral Z := ChowCycleGroups.reducedClosureIntegral x.val
  letI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian i
  have hi : i (genericPoint Z) = x.val := reducedClosure_genericImage x.val
  let s := frameGenericSection i (hi.symm ▸ hx) t ht
  let D := (sectionDivisorExists_conditional (LineBundles.pullbackLineBundle i L) s).exists.choose
  let W := (divisorCycleExists_conditional D).exists.choose
  symm
  exact chernOnCycles_single L r x s D W
    (sectionDivisorExists_conditional (LineBundles.pullbackLineBundle i L) s).exists.choose_spec
    (divisorCycleExists_conditional D).exists.choose_spec

attribute [local instance] specializationOrder in
private theorem tameCorrection_coeff [IsNoetherian X] [IsIntegral X] (hX : X.IsNormal)
    (L : LineBundle X) {r : ℤ} (s : RationalSection L.val) (x : CyclePoint X r)
    (hx : Order.coheight x.val = 1) {U : X.Opens} (hxU : x.val ∈ U)
    (u : Section L.val U) (hu : IsIso (sectionMap u)) (a b : X.functionFieldˣ)
    (hb : s.val = (b : X.functionField) • germ (genericPoint X) (generic_mem hxU) u)
    (y : CyclePoint X (r - 1)) {V : X.Opens} (hyV : y.val ∈ V)
    (v : Section L.val V) (hv : IsIso (sectionMap v)) (c : X.functionFieldˣ)
    (hc : s.val = (c : X.functionField) • germ (genericPoint X) (generic_mem hyV) v) :
    Scheme.ord a.val x.val * chernFrameCycle L x hxU u hu y =
      tameCycle hX x hx a b y - tameCycle hX x hx a c y := by
  let Z := reducedClosure x.val
  let i := reducedClosureι x.val
  letI : IsIntegral Z := ChowCycleGroups.reducedClosureIntegral x.val
  letI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian i
  have hi : i (genericPoint Z) = x.val := reducedClosure_genericImage x.val
  let s' := frameGenericSection i (hi.symm ▸ hxU) u hu
  let D := (sectionDivisorExists_conditional (LineBundles.pullbackLineBundle i L) s').exists.choose
  let W := (divisorCycleExists_conditional D).exists.choose
  change Scheme.ord a.val x.val * principalImage (r - 1) i W y =
    tameImage hX i (hi.symm ▸ hx) (r - 1) a b y -
      tameImage hX i (hi.symm ▸ hx) (r - 1) a c y
  by_cases hy : y.val ∈ Set.range i
  · obtain ⟨z, hz⟩ := hy
    have hzV : i z ∈ V := hz.symm ▸ hyV
    have hxV : i (genericPoint Z) ∈ V :=
      ((genericPoint_specializes z).map i.continuous).mem_open V.isOpen hzV
    have hy' : y = (⟨i z, hz.symm ▸ y.property⟩ : CyclePoint X (r - 1)) := Subtype.ext hz.symm
    rw [hy']
    refine (congrArg (fun n : ℤ ↦ n * principalImage (r - 1) i W
      ⟨i z, hz.symm ▸ y.property⟩) (congrArg (Scheme.ord a.val) hi.symm)).trans ?_
    exact capping_coefficient_as_tame_difference hX i (hi.symm ▸ hx)
      (hi.symm ▸ hxU) hxV u v hu hv a b c (hb.symm.trans hc) D W
      (sectionDivisorExists_conditional (LineBundles.pullbackLineBundle i L) s').exists.choose_spec
      (divisorCycleExists_conditional D).exists.choose_spec (r - 1) z hzV _
  · rw [principalImage_zero_off_range i _ W y hy, mul_zero]
    unfold tameImage
    rw [principalImage_zero_off_range i _ _ y hy, principalImage_zero_off_range i _ _ y hy, sub_zero]


/-- Chern descent follows from the local reciprocity law for the tame symbol.
The pointwise frame computation works for nonseparated schemes. -/
theorem chernPreservesRelations_of_tameReciprocity (hrec : NormalTameReciprocity.{u}) :
    chernPreservesRelationsType.{u} := by
  classical
  apply chernPreservesRelations_of_normalPrincipal
  intro k _ X _ hX p _ _ _ r hd L a
  let := noetherianOfFiniteType p
  obtain ⟨s⟩ := rationalSectionExists_conditional L
  obtain ⟨D, hs, _⟩ := sectionDivisorExists_conditional L s
  obtain ⟨W, hW, _⟩ := divisorCycleExists_conditional D
  choose U hx hη t ht b hb using fun x : CyclePoint X r ↦ existsFrameEquation L s x.val
  let A := cutCycle r (CartierAndWeilDivisors.principalWeil X (Additive.ofMul a)).val
  let B := cutCycle r W.val
  let S := A.support ∪ B.support
  let C (x : CyclePoint X r) := chernFrameCycle L x (hx x) (t x) (ht x)
  let T (x : CyclePoint X r) (c : X.functionFieldˣ) :=
    tameCycle hX x (codimOne_of_cyclePoint p hd x) a c
  have hA : A = ∑ x ∈ S, A x • Finsupp.single x 1 := by
    calc
      A = A.sum (fun x m ↦ Finsupp.single x m) := (Finsupp.sum_single A).symm
      _ = ∑ x ∈ A.support, A x • Finsupp.single x 1 := by simp only [Finsupp.sum, Finsupp.smul_single_one]
      _ = ∑ x ∈ S, A x • Finsupp.single x 1 := by
        apply Finset.sum_subset Finset.subset_union_left
        intro x _ h
        rw [Finsupp.notMem_support_iff.mp h, zero_smul]
  have he : (∑ x ∈ S, A x • C x) = ∑ x ∈ S, T x (b x) := by
    apply Finsupp.ext
    intro y
    obtain ⟨V, hy, hηV, v, hv, c, hc, hDc⟩ := hs y.val
    let P := (cutCycle r (CartierAndWeilDivisors.principalWeil X (Additive.ofMul c)).val).support
    have hsum := hrec hX p r hd a c (S ∪ P) (by
      intro x h
      rcases h with ha | hc
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr ha))
      · exact Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr hc))
    have hzero : (∑ x ∈ S, T x c y) = 0 := by
      have hxy := DFunLike.congr_fun hsum y
      have hsum' : (∑ x ∈ S, T x c y) = ∑ x ∈ S ∪ P, T x c y := by
        apply Finset.sum_subset Finset.subset_union_left
        intro x _ hxS
        have hna : Scheme.ord a.val x.val = 0 :=
          Finsupp.notMem_support_iff.mp (fun h ↦ hxS (Finset.mem_union_left _ h) : x ∉ A.support)
        have hnW : W.val x.val = 0 :=
          Finsupp.notMem_support_iff.mp (fun h ↦ hxS (Finset.mem_union_right _ h) : x ∉ B.support)
        let Z := reducedClosure x.val
        let i := reducedClosureι x.val
        letI : IsIntegral Z := ChowCycleGroups.reducedClosureIntegral x.val
        have hi : i (genericPoint Z) = x.val := reducedClosure_genericImage x.val
        change tameImage hX i _ (r - 1) a c y = 0
        by_cases hyi : y.val ∈ Set.range i
        · obtain ⟨z, hz⟩ := hyi
          have hxV : x.val ∈ V := hi ▸
            ((genericPoint_specializes z).map i.continuous).mem_open V.isOpen (hz.symm ▸ hy)
          have hnc := (hW x.val V hxV c hDc).symm.trans hnW
          rw [tameImage_zero hX i _ (r - 1) a c (hi.symm ▸ hna) (hi.symm ▸ hnc)]
          rfl
        · unfold tameImage
          exact principalImage_zero_off_range _ _ _ y hyi
      rw [hsum']
      simpa only [Finsupp.finsetSum_apply, Finsupp.zero_apply] using hxy
    simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, zsmul_eq_mul, Int.cast_id]
    have hcoeff (x : CyclePoint X r) :
        A x * C x y = T x (b x) y - T x c y :=
      tameCorrection_coeff hX L s x (codimOne_of_cyclePoint p hd x) (hx x) (t x) (ht x)
        a (b x) (hb x) y hy v hv c hc
    rw [show (∑ x ∈ S, A x * C x y) = ∑ x ∈ S, (T x (b x) y - T x c y) by
      exact Finset.sum_congr rfl (fun x _ ↦ hcoeff x), Finset.sum_sub_distrib, hzero, sub_zero]
  have hQ : (∑ x ∈ S, T x (b x)) ∈ RationalEquivalence X (r - 1) :=
    (RationalEquivalence X (r - 1)).sum_mem fun x _ ↦
      tameCycle_mem hX x (codimOne_of_cyclePoint p hd x) a (b x)
  have hc0 : cycleClass (r - 1) (∑ x ∈ S, T x (b x)) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr hQ
  change chernOnCycles L r A = 0
  calc
    _ = chernOnCycles L r (∑ x ∈ S, A x • Finsupp.single x 1) := congrArg _ hA
    _ = cycleClass (r - 1) (∑ x ∈ S, A x • C x) := by
      simp only [map_sum, map_zsmul, C, class_chernFrameCycle]
    _ = 0 := he ▸ hc0

theorem chernActionExists_of_descent (h : chernPreservesRelationsType.{u}) :
    chernActionExistsType.{u} := by
  intro k _ X p _ _ L r
  let := noetherianOfFiniteType p
  have hC : IsChernOnCycles L r (chernOnCycles L r) := chernOnCycles_correct p L r
  exact chernAction_of_cycleDescent L r (chernOnCycles L r) hC (h p L r _ hC)

section LocalTameComparison

open scoped nonZeroDivisors
open _root_.Specs.SchemeFoundations.ChowTameStalkComparison (toGenerization closureStalkMap)
open NormalLocalTameReciprocity (HeightOnePrime localMap localAlgebra valuationOrder
  localFractionRing localDimLE reduceUnit residueOrder quotientDimLE)

private theorem fractionOrder_eq_sub (A : Type*) [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [Ring.KrullDimLE 1 A] {K : Type*} [Field K]
    [Algebra A K] [IsFractionRing A K] (a b : A) (f : Kˣ) (hb : b ≠ 0)
    (h : f.val * algebraMap A K b = algebraMap A K a) :
    NormalLocalTameReciprocity.fractionOrder A f =
      ((Ring.ord A a).toNat : ℤ) - ((Ring.ord A b).toNat : ℤ) := by
  have hbK := (map_ne_zero_iff (algebraMap A K) (IsFractionRing.injective A K)).mpr hb
  have ha : a ≠ 0 := by
    intro ha
    rw [ha, map_zero] at h
    exact mul_ne_zero f.ne_zero hbK h
  have hna := mem_nonZeroDivisors_of_ne_zero ha
  have hnb := mem_nonZeroDivisors_of_ne_zero hb
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (Ring.ord_ne_top hna)
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (Ring.ord_ne_top hnb)
  unfold NormalLocalTameReciprocity.fractionOrder
  rw [(eq_div_iff_mul_eq hbK).mpr h, map_div₀, Ring.ordFrac_eq_ord A ha,
    Ring.ordFrac_eq_ord A hb, Ring.ordMonoidWithZeroHom_eq_coe A hna hm.symm,
    Ring.ordMonoidWithZeroHom_eq_coe A hnb hn.symm, ← WithZero.coe_div]
  change (m : ℤ) - (n : ℤ) = _
  simp [← hm, ← hn]

section

variable [IsIntegral X] [IsLocallyNoetherian X]

omit [IsLocallyNoetherian X] in
private theorem localMap_eq_stalk (y : X) (P : HeightOnePrime (X.presheaf.stalk y))
    (e : Localization.AtPrime P.ideal ≃+* X.presheaf.stalk (X.fromSpecStalk y P.val))
    (he : ∀ s : X.presheaf.stalk y,
      algebraMap (X.presheaf.stalk (X.fromSpecStalk y P.val)) X.functionField
        (e (algebraMap (X.presheaf.stalk y) (Localization.AtPrime P.ideal) s)) =
          algebraMap (X.presheaf.stalk y) X.functionField s)
    (s : Localization.AtPrime P.ideal) :
    localMap (K := X.functionField) P s =
      algebraMap (X.presheaf.stalk (X.fromSpecStalk y P.val)) X.functionField (e s) := by
  let R := X.presheaf.stalk y
  let A := Localization.AtPrime P.ideal
  letI := localAlgebra (K := X.functionField) P
  letI := IsLocalization.localization_isScalarTower_of_submonoid_le A X.functionField
    P.ideal.primeCompl (nonZeroDivisors R) P.ideal.primeCompl_le_nonZeroDivisors
  have h : localMap (K := X.functionField) P =
      (algebraMap (X.presheaf.stalk (X.fromSpecStalk y P.val)) X.functionField).comp e.toRingHom := by
    apply IsLocalization.ringHom_ext P.ideal.primeCompl
    ext s
    simp only [RingHom.comp_apply]
    exact (IsScalarTower.algebraMap_apply R A X.functionField s).symm.trans (he s).symm
  exact RingHom.congr_fun h s

private theorem valuationOrder_eq_scheme (y : X) (P : HeightOnePrime (X.presheaf.stalk y))
    (e : Localization.AtPrime P.ideal ≃+* X.presheaf.stalk (X.fromSpecStalk y P.val))
    (he : ∀ s : X.presheaf.stalk y,
      algebraMap (X.presheaf.stalk (X.fromSpecStalk y P.val)) X.functionField
        (e (algebraMap (X.presheaf.stalk y) (Localization.AtPrime P.ideal) s)) =
          algebraMap (X.presheaf.stalk y) X.functionField s)
    (horder : ∀ (a b : Localization.AtPrime P.ideal) (f : X.functionFieldˣ),
      b ≠ 0 →
      f.val * algebraMap (X.presheaf.stalk (X.fromSpecStalk y P.val)) X.functionField (e b) =
        algebraMap (X.presheaf.stalk (X.fromSpecStalk y P.val)) X.functionField (e a) →
      Scheme.ord f.val (X.fromSpecStalk y P.val) =
        ((Ring.ord _ a).toNat : ℤ) - ((Ring.ord _ b).toNat : ℤ))
    (f : X.functionFieldˣ) :
    valuationOrder P f = Scheme.ord f.val (X.fromSpecStalk y P.val) := by
  let A := Localization.AtPrime P.ideal
  letI := localAlgebra (K := X.functionField) P
  letI : IsFractionRing A X.functionField := localFractionRing (K := X.functionField) P
  letI : Ring.KrullDimLE 1 A := localDimLE P
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors A) f.val
  have hb : (b : A) ≠ 0 := nonZeroDivisors.ne_zero b.property
  change f.val * localMap (K := X.functionField) P b = localMap (K := X.functionField) P a at hab
  have hab' := hab
  rw [localMap_eq_stalk y P e he, localMap_eq_stalk y P e he] at hab'
  exact (fractionOrder_eq_sub A a b f hb hab).trans (horder a b f hb hab').symm

private theorem map_localLift_eq_scheme (y : X) (P : HeightOnePrime (X.presheaf.stalk y))
    (e : Localization.AtPrime P.ideal ≃+* X.presheaf.stalk (X.fromSpecStalk y P.val))
    (he : ∀ s : X.presheaf.stalk y,
      algebraMap (X.presheaf.stalk (X.fromSpecStalk y P.val)) X.functionField
        (e (algebraMap (X.presheaf.stalk y) (Localization.AtPrime P.ideal) s)) =
          algebraMap (X.presheaf.stalk y) X.functionField s)
    (horder : ∀ (a b : Localization.AtPrime P.ideal) (f : X.functionFieldˣ),
      b ≠ 0 →
      f.val * algebraMap (X.presheaf.stalk (X.fromSpecStalk y P.val)) X.functionField (e b) =
        algebraMap (X.presheaf.stalk (X.fromSpecStalk y P.val)) X.functionField (e a) →
      Scheme.ord f.val (X.fromSpecStalk y P.val) =
        ((Ring.ord _ a).toNat : ℤ) - ((Ring.ord _ b).toNat : ℤ))
    (a b : X.functionFieldˣ) (w : (Localization.AtPrime P.ideal)ˣ)
    (hw : Units.map (localMap (K := X.functionField) P) w =
      NormalLocalTameReciprocity.tameRatio P a b) :
    Units.map (algebraMap (X.presheaf.stalk (X.fromSpecStalk y P.val)) X.functionField)
      (Units.map e.toMonoidHom w) =
        a ^ Scheme.ord b.val (X.fromSpecStalk y P.val) *
          b ^ (-Scheme.ord a.val (X.fromSpecStalk y P.val)) := by
  have hval (f : X.functionFieldˣ) :=
    valuationOrder_eq_scheme y P e he horder f
  rw [NormalLocalTameReciprocity.tameRatio, hval a, hval b] at hw
  apply Units.ext
  change algebraMap (X.presheaf.stalk (X.fromSpecStalk y P.val)) X.functionField (e w.val) = _
  rw [← localMap_eq_stalk y P e he]
  exact congrArg Units.val hw

end

section

attribute [local instance] specializationOrder
set_option backward.isDefEq.respectTransparency false

private theorem residue_transport {R : Type u} [CommRing R] (P : HeightOnePrime R)
    {K L : Type u} [Field K] [Field L] (f : K ≃+* L) (g : L ≃+* P.ideal.ResidueField)
    (eκ : K ≃+* P.ideal.ResidueField) (ρ : R → P.ideal.ResidueField)
    (h₁ : ∀ s : R, ρ s = algebraMap R P.ideal.ResidueField s)
    (h₂ : ∀ s : R, g (f (eκ.symm (ρ s))) = algebraMap R P.ideal.ResidueField s)
    (t : K) : g (f t) = eκ t := by
  let e := (eκ.symm.trans f).trans g
  have he : e.toRingHom = RingHom.id _ := by
    apply IsFractionRing.ringHom_ext (A := R ⧸ P.ideal)
    intro a
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective a
    change g (f (eκ.symm (algebraMap R P.ideal.ResidueField s))) =
      algebraMap R P.ideal.ResidueField s
    rw [← h₁]
    exact (h₂ s).trans (h₁ s).symm
  have ht := DFunLike.congr_fun he (eκ t)
  change g (f (eκ.symm (eκ t))) = eκ t at ht
  simpa only [RingEquiv.symm_apply_apply] using ht

private theorem residueEquiv_comp {X : Scheme.{u}} (y : X)
    (P : HeightOnePrime (X.presheaf.stalk y))
    (e : Localization.AtPrime P.ideal ≃+* X.presheaf.stalk (X.fromSpecStalk y P.val))
    (eκ : X.residueField (X.fromSpecStalk y P.val) ≃+* P.ideal.ResidueField)
    {L : Type u} [Field L] (f : X.residueField (X.fromSpecStalk y P.val) ≃+* L)
    (g : L ≃+* P.ideal.ResidueField)
    (he : ∀ s : X.presheaf.stalk y,
      e (algebraMap (X.presheaf.stalk y) (Localization.AtPrime P.ideal) s) =
        toGenerization y P.val s)
    (heκ : ∀ s, eκ (X.residue _ (e s)) = IsLocalRing.residue _ s)
    (hgf : ∀ s : X.presheaf.stalk y,
      g (f (X.residue _ (toGenerization y P.val s))) = algebraMap _ _ s)
    (t : X.residueField (X.fromSpecStalk y P.val)) :
    g (f t) = eκ t := by
  let R := X.presheaf.stalk y
  let x := X.fromSpecStalk y P.val
  have hb (s : R) : eκ (X.residue x (toGenerization y P.val s)) =
      algebraMap R P.ideal.ResidueField s := by
    rw [← he, heκ]
    exact (IsScalarTower.algebraMap_apply R (Localization.AtPrime P.ideal)
      P.ideal.ResidueField s).symm
  apply residue_transport P f g eκ (fun s : R ↦ eκ (X.residue x (toGenerization y P.val s))) hb
      (fun s ↦ ?_) t
  simpa only [RingEquiv.symm_apply_apply] using hgf s

private theorem principalImage_residue_eq {X : Scheme.{u}} [IsNoetherian X]
    (r : ℤ) (y : CyclePoint X r) (P : HeightOnePrime (X.presheaf.stalk y.val))
    (hR : ringKrullDim (X.presheaf.stalk y.val) = 2) :
    let R := X.presheaf.stalk y.val
    let x := X.fromSpecStalk y.val P.val
    let Z := reducedClosure x
    let i := reducedClosureι x
    ∀ [IsDomain R] [IsIntegral Z] (z : Z) (hz : i z = y.val) (_hco : Order.coheight z = 1)
      (q : (R ⧸ P.ideal) ≃+* Z.presheaf.stalk z)
      (_hq : ∀ s : R, q (Ideal.Quotient.mk _ s) = closureStalkMap x y.val z hz s),
      letI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian i
      ∀ (g : Z.functionField ≃+* P.ideal.ResidueField)
        (_hg : ∀ s : R, g (algebraMap (Z.presheaf.stalk z) Z.functionField
          (closureStalkMap x y.val z hz s)) = algebraMap R P.ideal.ResidueField s)
        (v : Z.functionFieldˣ) (D : WeilDiv Z)
        (_hD : ∀ t, weilCoefficient D t = Scheme.ord v.val t),
        principalImage r i D y = residueOrder P hR (Units.map g.toMonoidHom v) := by
  intro R x Z i hdom hZ z hz hco q hq g hg v D hD
  let A := R ⧸ P.ideal
  have hqg (s : A) : g (algebraMap (Z.presheaf.stalk z) Z.functionField (q s)) =
      algebraMap A P.ideal.ResidueField s := by
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
    rw [hq]
    exact hg s
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective A (g v.val)
  have hb₀ : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have hmul := (eq_div_iff_mul_eq
    (map_ne_zero_iff _ (IsFractionRing.injective A P.ideal.ResidueField) |>.mpr hb₀)).mp hab.symm
  have hmult : v.val * algebraMap (Z.presheaf.stalk z) Z.functionField (q b) =
      algebraMap (Z.presheaf.stalk z) Z.functionField (q a) := by
    apply g.injective
    rw [map_mul, hqg, hqg]
    exact hmul
  rw [ChowTameStalkComparison.principalImageAt r y P.val z hz hco q v D hD a b hb₀ hmult]
  letI := quotientDimLE P hR
  exact (fractionOrder_eq_sub A a b (Units.map g.toMonoidHom v) hb₀ hmul).symm

private theorem tameImage_eq_of_genericResidue {X Z : Scheme.{u}}
    [IsNoetherian X] [IsIntegral X] [IsIntegral Z]
    (hX : X.IsNormal) (i : Z ⟶ X) [IsClosedImmersion i]
    (x : X) (hx : i (genericPoint Z) = x) (hco : Order.coheight x = 1)
    (r : ℤ) (a b : X.functionFieldˣ)
    (f : X.residueField x ≃+* Z.functionField)
    (hf : ∀ s : X.presheaf.stalk x, f (X.residue x s) =
      ((X.presheaf.stalkCongr (.of_eq hx.symm)).hom ≫ i.stalkMap (genericPoint Z)) s)
    (t : (X.residueField x)ˣ) (ht : unsignedTameSymbol hX x hco a b = t) :
    letI := LocallyOfFiniteType.isLocallyNoetherian i
    tameImage hX i (hx.symm ▸ hco) r a b =
      principalImage r i (CartierAndWeilDivisors.principalWeil Z
        (Additive.ofMul (Units.map f.toMonoidHom t))) := by
  subst x
  have hF : f = closedGenericResidueEquiv i := by
    ext k
    obtain ⟨s, rfl⟩ := X.residue_surjective _ k
    rw [closedGenericResidueEquiv_apply, hf]
    simp [TopCat.Presheaf.stalkCongr_hom]
  subst f
  unfold tameImage
  rw [ht]

private theorem tameCycle_eq_residueOrder {X : Scheme.{u}} [IsNoetherian X] [IsIntegral X]
    (hX : X.IsNormal) {r : ℤ} (y : CyclePoint X (r - 1))
    (hR : ringKrullDim (X.presheaf.stalk y.val) = 2) (hy : Order.coheight y.val = 2)
    (a b : X.functionFieldˣ) (P : HeightOnePrime (X.presheaf.stalk y.val))
    (w : (Localization.AtPrime P.ideal)ˣ)
    (hw : Units.map (localMap (K := X.functionField) P) w =
      NormalLocalTameReciprocity.tameRatio P a b)
    (x : CyclePoint X r) (hx : Order.coheight x.val = 1)
    (heq : x.val = X.fromSpecStalk y.val P.val) :
    tameCycle hX x hx a b y = residueOrder P hR (reduceUnit P w) := by
  obtain ⟨u, hu⟩ := x
  dsimp only at heq hx
  subst u
  let x₀ := X.fromSpecStalk y.val P.val
  let Z := reducedClosure x₀
  let i := reducedClosureι x₀
  obtain ⟨e, eκ, he, heK, heκ, horder⟩ := ChowTameStalkComparison.stalkLocalization y.val P.val
  obtain ⟨⟨z, hz, _⟩, hZ, hi, hq, f, g, hf, hgf, hg⟩ :=
    ChowTameStalkComparison.closureComparison y.val hy P.val P.property
  letI : IsIntegral Z := hZ
  letI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian i
  obtain ⟨hco, q, hq⟩ := hq z hz
  let t := Units.map (X.residue x₀).hom.toMonoidHom (Units.map e.toMonoidHom w)
  let v := Units.map f.toMonoidHom t
  have ht : unsignedTameSymbol hX x₀ hx a b = t :=
    unsignedTameSymbol_eq hX x₀ hx a b (Units.map e.toMonoidHom w)
      (map_localLift_eq_scheme y.val P e heK (horder P.property) a b w hw)
  have hres : Units.map g.toMonoidHom v = reduceUnit P w := by
    apply Units.ext
    change g (f (X.residue x₀ (e w.val))) = IsLocalRing.residue _ w.val
    exact (residueEquiv_comp y.val P e eκ f g he heκ hgf
      (X.residue x₀ (e w.val))).trans (heκ w.val)
  change tameImage hX i (hi.symm ▸ hx) (r - 1) a b y = _
  rw [tameImage_eq_of_genericResidue hX i x₀ hi hx (r - 1) a b f hf t ht]
  rw [← hres]
  exact principalImage_residue_eq (r - 1) y P hR z hz hco q hq g (hg z hz) v _ (fun _ ↦ rfl)

end

attribute [local instance] specializationOrder in
private theorem tameCycle_away [IsNoetherian X] [IsIntegral X] (hX : X.IsNormal)
    {r : ℤ} (x : CyclePoint X r) (hx : Order.coheight x.val = 1)
    (a b : X.functionFieldˣ) (y : CyclePoint X (r - 1))
    (hy : ¬ x.val ⤳ y.val) : tameCycle hX x hx a b y = 0 := by
  unfold tameCycle tameImage
  exact ChowTameStalkComparison.principalImageAway (r - 1) y x.val _ hy

attribute [local instance] specializationOrder in
private theorem tameCycle_sum_at [IsNoetherian X] [IsIntegral X]
    (hX : X.IsNormal) {r : ℤ} (h : ∀ x : CyclePoint X r, Order.coheight x.val = 1)
    (a b : X.functionFieldˣ) (S : Finset (CyclePoint X r))
    (hS : ∀ x : CyclePoint X r, (Scheme.ord a.val x.val ≠ 0 ∨ Scheme.ord b.val x.val ≠ 0) →
      x ∈ S) (y : CyclePoint X (r - 1)) :
    (∑ x ∈ S, tameCycle hX x (h x) a b) y =
      ∑ᶠ x : {x : CyclePoint X r // x.val ⤳ y.val}, tameCycle hX x.val (h x.val) a b y := by
  classical
  let T (x : CyclePoint X r) := tameCycle hX x (h x) a b y
  rw [Finsupp.finsetSum_apply]
  change (∑ x ∈ S, T x) = ∑ᶠ x : {x : CyclePoint X r // x.val ⤳ y.val}, T x.val
  rw [finsum_eq_sum_of_support_subset _ (s := S.subtype (fun x ↦ x.val ⤳ y.val))]
  · rw [Finset.sum_subtype_eq_sum_filter]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro x hx hfilter
    exact tameCycle_away hX x (h x) a b y (fun hs ↦ hfilter (Finset.mem_filter.mpr ⟨hx, hs⟩))
  · intro x hx
    apply Finset.mem_subtype.mpr
    by_contra hxs
    have hzero := not_or.mp (mt (hS x.val) hxs)
    let Z := reducedClosure x.val.val
    let i := reducedClosureι x.val.val
    letI : IsIntegral Z := ChowCycleGroups.reducedClosureIntegral x.val.val
    have hi : i (genericPoint Z) = x.val.val := reducedClosure_genericImage x.val.val
    apply hx
    change tameImage hX i (hi.symm ▸ h x.val) (r - 1) a b y = 0
    rw [tameImage_zero hX i _ (r - 1) a b (hi.symm ▸ not_ne_iff.mp hzero.1)
      (hi.symm ▸ not_ne_iff.mp hzero.2)]
    rfl

attribute [local instance] specializationOrder in
private theorem normalTameReciprocity
    (hlift : NormalLocalTameReciprocity.liftExistsType.{u,u})
    (hrec : NormalLocalTameReciprocity.reciprocityType.{u,u}) : NormalTameReciprocity.{u} := by
  classical
  intro k _ X _ hX p _ _ _ r hd a b S hS
  letI := noetherianOfFiniteType p
  apply Finsupp.ext
  intro y
  let R := X.presheaf.stalk y.val
  letI : IsIntegrallyClosed R := (hX y.val).2
  obtain ⟨hR, e, he⟩ := ChowTameStalkComparison.heightOneCyclePoints p r hd y
  have hy : Order.coheight y.val = 2 := by
    apply WithBot.coe_injective
    exact (ringKrullDim_stalk_eq_coheight y.val).symm.trans hR
  choose w hw using fun P : NormalLocalTameReciprocity.HeightOnePrime R ↦
    (hlift (R := R) hR a b P).exists
  obtain ⟨_, hsum⟩ := hrec (R := R) hR a b w hw
  rw [tameCycle_sum_at hX (codimOne_of_cyclePoint p hd) a b S hS y, Finsupp.zero_apply]
  rw [← finsum_comp_equiv e, ← hsum]
  apply finsum_congr
  intro P
  exact tameCycle_eq_residueOrder hX y hR hy a b P (w P) (hw P) (e P).val
    (codimOne_of_cyclePoint p hd (e P).val) (he P)

/-- Chern descent conditional on the two normal local tame reciprocity statements. -/
theorem chernPreservesRelations_conditional
    (hlift : NormalLocalTameReciprocity.liftExistsType.{u,u})
    (hrec : NormalLocalTameReciprocity.reciprocityType.{u,u}) :
    chernPreservesRelationsType.{u} :=
  chernPreservesRelations_of_tameReciprocity (normalTameReciprocity hlift hrec)

/-- The induced operation on the Chow quotient under the normal local reciprocity premises. -/
theorem chernActionExists_conditional
    (hlift : NormalLocalTameReciprocity.liftExistsType.{u,u})
    (hrec : NormalLocalTameReciprocity.reciprocityType.{u,u}) :
    chernActionExistsType.{u} :=
  chernActionExists_of_descent (chernPreservesRelations_conditional hlift hrec)

end LocalTameComparison

end

end SchemeFoundations.ChowFirstChernAction

universe v8_closure_fb71db68adccecb2_u0
theorem _root_.«SchemeFoundations».«ChowFirstChernAction».«chernActionExists» : _root_.«Specs».«SchemeFoundations».«ChowFirstChernAction».«chernActionExistsType».{v8_closure_fb71db68adccecb2_u0} :=
  @_root_.«SchemeFoundations».«ChowFirstChernAction».«chernActionExists_conditional».{v8_closure_fb71db68adccecb2_u0} (@_root_.«SchemeFoundations».«NormalLocalTameReciprocity».«liftExists».{v8_closure_fb71db68adccecb2_u0, v8_closure_fb71db68adccecb2_u0}) (@_root_.«SchemeFoundations».«NormalLocalTameReciprocity».«reciprocity».{v8_closure_fb71db68adccecb2_u0, v8_closure_fb71db68adccecb2_u0})
theorem _root_.«SchemeFoundations».«ChowFirstChernAction».«chernOnCyclesExists» : _root_.«Specs».«SchemeFoundations».«ChowFirstChernAction».«chernOnCyclesExistsType».{v8_closure_fb71db68adccecb2_u0} :=
  @_root_.«SchemeFoundations».«ChowFirstChernAction».«chernOnCyclesExists_conditional».{v8_closure_fb71db68adccecb2_u0}
theorem _root_.«SchemeFoundations».«ChowFirstChernAction».«chernPreservesRelations» : _root_.«Specs».«SchemeFoundations».«ChowFirstChernAction».«chernPreservesRelationsType».{v8_closure_fb71db68adccecb2_u0} :=
  @_root_.«SchemeFoundations».«ChowFirstChernAction».«chernPreservesRelations_conditional».{v8_closure_fb71db68adccecb2_u0} (@_root_.«SchemeFoundations».«NormalLocalTameReciprocity».«liftExists».{v8_closure_fb71db68adccecb2_u0, v8_closure_fb71db68adccecb2_u0}) (@_root_.«SchemeFoundations».«NormalLocalTameReciprocity».«reciprocity».{v8_closure_fb71db68adccecb2_u0, v8_closure_fb71db68adccecb2_u0})
theorem _root_.«SchemeFoundations».«ChowFirstChernAction».«divisorCycleExists» : _root_.«Specs».«SchemeFoundations».«ChowFirstChernAction».«divisorCycleExistsType».{v8_closure_fb71db68adccecb2_u0} :=
  @_root_.«SchemeFoundations».«ChowFirstChernAction».«divisorCycleExists_conditional».{v8_closure_fb71db68adccecb2_u0}
theorem _root_.«SchemeFoundations».«ChowFirstChernAction».«flatCompatibility» : _root_.«Specs».«SchemeFoundations».«ChowFirstChernAction».«flatCompatibilityType».{v8_closure_fb71db68adccecb2_u0} :=
  @_root_.«SchemeFoundations».«ChowFirstChernAction».«flatCompatibility_conditional».{v8_closure_fb71db68adccecb2_u0}
theorem _root_.«SchemeFoundations».«ChowFirstChernAction».«properCycleProjection» : _root_.«Specs».«SchemeFoundations».«ChowFirstChernAction».«properCycleProjectionType».{v8_closure_fb71db68adccecb2_u0} :=
  @_root_.«SchemeFoundations».«ChowFirstChernAction».«properCycleProjection_conditional».{v8_closure_fb71db68adccecb2_u0}
theorem _root_.«SchemeFoundations».«ChowFirstChernAction».«properProjection» : _root_.«Specs».«SchemeFoundations».«ChowFirstChernAction».«properProjectionType».{v8_closure_fb71db68adccecb2_u0} :=
  @_root_.«SchemeFoundations».«ChowFirstChernAction».«properProjection_conditional».{v8_closure_fb71db68adccecb2_u0}
theorem _root_.«SchemeFoundations».«ChowFirstChernAction».«rationalSectionExists» : _root_.«Specs».«SchemeFoundations».«ChowFirstChernAction».«rationalSectionExistsType».{v8_closure_fb71db68adccecb2_u0} :=
  @_root_.«SchemeFoundations».«ChowFirstChernAction».«rationalSectionExists_conditional».{v8_closure_fb71db68adccecb2_u0}
theorem _root_.«SchemeFoundations».«ChowFirstChernAction».«respectsIsomorphism» : _root_.«Specs».«SchemeFoundations».«ChowFirstChernAction».«respectsIsomorphismType».{v8_closure_fb71db68adccecb2_u0} :=
  @_root_.«SchemeFoundations».«ChowFirstChernAction».«respectsIsomorphism_conditional».{v8_closure_fb71db68adccecb2_u0}
theorem _root_.«SchemeFoundations».«ChowFirstChernAction».«sectionChange» : _root_.«Specs».«SchemeFoundations».«ChowFirstChernAction».«sectionChangeType».{v8_closure_fb71db68adccecb2_u0} :=
  @_root_.«SchemeFoundations».«ChowFirstChernAction».«sectionChange_conditional».{v8_closure_fb71db68adccecb2_u0}
theorem _root_.«SchemeFoundations».«ChowFirstChernAction».«sectionDivisorExists» : _root_.«Specs».«SchemeFoundations».«ChowFirstChernAction».«sectionDivisorExistsType».{v8_closure_fb71db68adccecb2_u0} :=
  @_root_.«SchemeFoundations».«ChowFirstChernAction».«sectionDivisorExists_conditional».{v8_closure_fb71db68adccecb2_u0}
theorem _root_.«SchemeFoundations».«ChowFirstChernAction».«tensorAdditivity» : _root_.«Specs».«SchemeFoundations».«ChowFirstChernAction».«tensorAdditivityType».{v8_closure_fb71db68adccecb2_u0} :=
  @_root_.«SchemeFoundations».«ChowFirstChernAction».«tensorAdditivity_conditional».{v8_closure_fb71db68adccecb2_u0}

import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CartierConormalFrameTransport
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CartierSquareZeroChartTransport
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ContractedCurveCartierDegree
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierFlatModuleCycles
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierAndWeilDivisors
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierSquareZeroChartTransport
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ContractedCurveCartierDegree
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace SchemeFoundations.CartierConormalFrameTransport

open Specs.SchemeFoundations.CartierConormalFrameTransport
open Specs.SchemeFoundations.CartierSquareZeroChartTransport (mapToConormal_with_chartType)
open Specs.SchemeFoundations.ContractedCurveCartierDegree (pullback_cartier_inverseType)
open Specs.SchemeFoundations.SurfaceDivisorIntersection (RepresentsEffective)
open DivisorSpecs

open private chartIdeal_comap from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierFlatModuleCycles

/-- Flat inverse image preserves both Cartier regularity and the affine generators. -/
theorem flatPullbackCartierEquations_conditional : flatPullbackCartierEquationsType.{u} := by
  intro X W a _ I hI
  have hchart (U : X.affineOpens) (V : W.affineOpens) (h : V.1 ≤ a ⁻¹ᵁ U.1)
      (r : Γ(X, U.1)) (hr : r ∈ nonZeroDivisors _) (hspan : I.ideal U = Ideal.span {r}) :
      a.appLE U.1 V.1 h r ∈ nonZeroDivisors _ ∧
        (I.comap a).ideal V = Ideal.span {a.appLE U.1 V.1 h r} := by
    let f := a.appLE U.1 V.1 h
    let : Algebra Γ(X, U.1) Γ(W, V.1) := f.hom.toAlgebra
    let : Module.Flat Γ(X, U.1) Γ(W, V.1) := a.flat_appLE U.2 V.2 h
    constructor
    · apply mem_nonZeroDivisors_iff_left.mpr
      have hr' : IsSMulRegular Γ(X, U.1) r := (isRegular_iff_mem_nonZeroDivisors.mpr hr).left
      have hf := hr'.of_flat (S := Γ(W, V.1))
      intro c hc
      apply hf
      change f r * c = f r * 0
      rwa [mul_zero]
    · rw [chartIdeal_comap I a U V h, hspan, Ideal.map_span, Set.image_singleton]
  refine ⟨?_, hchart⟩
  intro x
  obtain ⟨U, hx, r, hr, hspan⟩ := hI (a x)
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    W.isBasis_affineOpens.exists_subset_of_mem_open
      (show x ∈ a ⁻¹ᵁ U.1 from hx) (a ⁻¹ᵁ U.1).2
  exact ⟨⟨V, hV⟩, hxV, _, hchart U ⟨V, hV⟩ hVU r hr hspan⟩

section NegativeCartier

open LineBundleSpecs
open private section_of_local_fields fieldValue_injective fieldValue_res
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierAndWeilDivisors
open private extendPresheaf extendPresheaf_fac from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

private theorem neg_hasEquation {X : Scheme.{u}} [IsIntegral X] {D : CartierDiv X}
    {U : X.Opens} {f : X.functionFieldˣ} (h : HasEquation D U f) :
    HasEquation (-D) U f⁻¹ := by
  intro x
  change (D.toMul.val ⟨x.1, trivial⟩)⁻¹ = equationClass x.1 f⁻¹
  rw [h x, map_inv]

variable {X : Scheme.{u}} [IsIntegral X] {I : X.IdealSheafData}
  {hI : IsEffectiveCartier I} {D : CartierDiv X}

private theorem inverseCartier_stalk_value (hD : RepresentsEffective ⟨I, hI⟩ D)
    {W : X.Opens} (s : FractionalSection (-D) W) (x : W) :
    ∃ (U : X.affineOpens) (hx : x.1 ∈ U.1) (r : Γ(X, U.1))
      (_ : I.ideal U = Ideal.span {r}) (m : X.presheaf.stalk x.1),
      algebraMap (X.presheaf.stalk x.1) X.functionField
        (X.presheaf.germ U.1 x.1 hx r * m) = fractionalValue s x := by
  obtain ⟨U, hx, r, hr, hspan⟩ := hI x.1
  let : Nonempty U.1 := ⟨⟨x.1, hx⟩⟩
  let f : X.functionFieldˣ := Units.mk0 (X.germToFunctionField U.1 r)
    (fun h ↦ (mem_nonZeroDivisors_iff_ne_zero.mp hr)
      (X.germToFunctionField_injective U.1 (h.trans (map_zero _).symm)))
  have hf : HasEquation D U.1 f := hD U r hr hspan
  obtain ⟨m, hm⟩ := s.property x f⁻¹ ((neg_hasEquation hf) ⟨x.1, hx⟩).symm
  refine ⟨U, hx, r, hspan, m, ?_⟩
  change fractionalValue s x = (↑(f⁻¹)⁻¹ : X.functionField) * _ at hm
  rw [map_mul, X.algebraMap_germ_eq_germToFunctionField hx, hm, inv_inv]
  rfl

private theorem inverseCartier_exists_regular (hD : RepresentsEffective ⟨I, hI⟩ D)
    {W : X.Opens} (s : FractionalSection (-D) W) :
    ∃ r : Γ(X, W), ∀ x : W, sectionInField x r = fractionalValue s x :=
  section_of_local_fields _ s.val.property (fun x ↦ by
    obtain ⟨U, hx, r, _, m, hm⟩ := inverseCartier_stalk_value hD s x
    exact ⟨X.presheaf.germ U.1 x.1 hx r * m, hm⟩)

private def inverseCartier_regular (hD : RepresentsEffective ⟨I, hI⟩ D)
    {W : X.Opens} (s : FractionalSection (-D) W) : Γ(X, W) :=
  (inverseCartier_exists_regular hD s).choose

private theorem inverseCartier_regular_value (hD : RepresentsEffective ⟨I, hI⟩ D)
    {W : X.Opens} (s : FractionalSection (-D) W) (x : W) :
    sectionInField x (inverseCartier_regular hD s) = fractionalValue s x :=
  (inverseCartier_exists_regular hD s).choose_spec x

private theorem section_eq_of_field_values {W : X.Opens} (r r' : Γ(X, W))
    (h : ∀ x : W, sectionInField x r = sectionInField x r') : r = r' := by
  apply TopCat.Presheaf.section_ext X.sheaf W
  intro x hx
  exact congrArg (X.presheaf.germ W x hx) (fieldValue_injective ⟨x, hx⟩ (h ⟨x, hx⟩))

private theorem inverseCartier_regular_mem (hD : RepresentsEffective ⟨I, hI⟩ D)
    {W : X.Opens} (s : FractionalSection (-D) W) :
    (I.subschemeι.app W) (inverseCartier_regular hD s) = 0 := by
  let j := I.subschemeι
  let r := inverseCartier_regular hD s
  apply TopCat.Presheaf.section_ext I.subscheme.sheaf (j ⁻¹ᵁ W)
  intro z hz
  have hx : j z ∈ W := hz
  obtain ⟨U, hxU, t, ht, m, hm⟩ := inverseCartier_stalk_value hD s ⟨j z, hx⟩
  have hg : X.presheaf.germ W (j z) hx r = X.presheaf.germ U.1 (j z) hxU t * m := by
    apply IsFractionRing.injective (X.presheaf.stalk (j z)) X.functionField
    exact (inverseCartier_regular_value hD s ⟨j z, hx⟩).trans hm.symm
  have ht' : j.app U.1 t = 0 :=
    RingHom.mem_ker.mp (by
      rw [Scheme.IdealSheafData.ker_subschemeι_app]
      rw [ht]
      exact Ideal.subset_span (Set.mem_singleton t))
  change ((j.app W ≫ I.subscheme.presheaf.germ (j ⁻¹ᵁ W) z hz) r) =
    (I.subscheme.presheaf.germ (j ⁻¹ᵁ W) z hz).hom 0
  rw [map_zero]
  erw [← Scheme.Hom.germ_stalkMap, CommRingCat.comp_apply, hg, map_mul]
  have ht'' : j.stalkMap z (X.presheaf.germ U.1 (j z) hxU t) = 0 := by
    change (X.presheaf.germ U.1 (j z) hxU ≫ j.stalkMap z) t = 0
    erw [Scheme.Hom.germ_stalkMap, CommRingCat.comp_apply, ht', map_zero]
  rw [ht'', zero_mul]

set_option backward.isDefEq.respectTransparency false in
private def inverseCartier_presheaf_hom (hD : RepresentsEffective ⟨I, hI⟩ D) :
    fractionalPresheaf (-D) ⟶ (unit X).val :=
  PresheafOfModules.homMk
    { app W := AddCommGrpCat.ofHom
        { toFun := inverseCartier_regular hD
          map_zero' := by
            apply section_eq_of_field_values
            intro x
            rw [inverseCartier_regular_value, map_zero]
            rfl
          map_add' := by
            intro s t
            apply section_eq_of_field_values
            intro x
            rw [inverseCartier_regular_value, map_add, inverseCartier_regular_value,
              inverseCartier_regular_value]
            rfl }
      naturality {U V} i := by
        apply AddCommGrpCat.hom_ext
        apply AddMonoidHom.ext
        intro s
        change inverseCartier_regular hD ((fractionalPresheaf (-D)).map i s) =
          X.presheaf.map i (inverseCartier_regular hD s)
        apply section_eq_of_field_values
        intro x
        rw [inverseCartier_regular_value]
        change fractionalValue s (i.unop x) =
          sectionInField x (X.presheaf.map i.unop.op (inverseCartier_regular hD s))
        exact (inverseCartier_regular_value hD s (i.unop x)).symm.trans
          (fieldValue_res i.unop x (inverseCartier_regular hD s)).symm }
    (fun U a s ↦ by
      apply section_eq_of_field_values
      intro x
      let r : Γ(X, U.unop) := a
      change sectionInField x (inverseCartier_regular hD (a • s)) =
        sectionInField x (r * inverseCartier_regular hD s)
      rw [inverseCartier_regular_value, map_mul, inverseCartier_regular_value]
      rfl)

private def inverseCartier_toUnit (hD : RepresentsEffective ⟨I, hI⟩ D) :
    associatedModule (-D) ⟶ unit X :=
  extendPresheaf (inverseCartier_presheaf_hom hD)

private theorem inverseCartier_toUnit_apply (hD : RepresentsEffective ⟨I, hI⟩ D)
    {W : X.Opens} (s : FractionalSection (-D) W) :
    (inverseCartier_toUnit hD).app W ((toAssociatedModule (-D)).app (op W) s) =
      inverseCartier_regular hD s :=
  by
    have h := extendPresheaf_fac (inverseCartier_presheaf_hom hD)
    exact congrArg (fun f ↦ f.app (op W) s) h

end NegativeCartier

section ConormalIso

open LineBundleSpecs
open Specs.SchemeFoundations.NilpotentCartierThickeningLayers
open Specs.SchemeFoundations.ExceptionalPointConormal (pullSection)
open private pullback_frame toAssociatedModule_isIso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierAndWeilDivisors
open private isIso_of_locally_app isIso_sectionMap_iff from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

set_option backward.isDefEq.respectTransparency false in
private theorem layerChartValue_injective {W : Scheme.{u}} (J : W.IdealSheafData)
    {L : (thickening J 1).Modules} (e : LayerComparison J 1 L) (V : W.Opens) :
    Function.Injective (layerChartValue J e V) := by
  let V' := thickeningι J 2 ⁻¹ᵁ V
  let f := thickeningLayerMap J 1
  let G := SheafOfModules.evaluation (thickening J 2).ringCatSheaf (op V')
  let E := (PreservesKernel.iso G f).trans (ModuleCat.kernelIsoKer (G.map f))
  have hE : E.hom ≫ ModuleCat.ofHom (G.map f).hom.ker.subtype = G.map (kernel.ι f) := by
    rw [Iso.trans_hom, Category.assoc, ModuleCat.kernelIsoKer_hom_ker_subtype,
      PreservesKernel.iso_hom, kernelComparison_comp_ι]
  have hι : Function.Injective (Scheme.Modules.Hom.app (layerInclusion J 1) V') := by
    change Function.Injective (G.map (kernel.ι f))
    rw [← hE]
    exact Subtype.val_injective.comp (ConcreteCategory.bijective_of_isIso E.hom).1
  refine (hι.comp (ConcreteCategory.bijective_of_isIso (e.hom.app V')).1).comp ?_
  unfold pushChartSection
  have he : IsIso (L.presheaf.map
      (eqToHom (thickeningTransition_preimage J (Nat.succ_le_succ (Nat.zero_le 1)) V)).op) :=
    inferInstance
  exact (cast_bijective _).injective.comp (ConcreteCategory.bijective_of_isIso _).1

private theorem restrict_frame {T : Scheme.{u}} {L : T.Modules} {U V : T.Opens}
    (h : V ≤ U) {s : Γ(L, U)} (hs : IsIso (sectionMap s)) :
    IsIso (sectionMap (restrictSection (homOfLE h) s)) := by
  refine (isIso_sectionMap_iff _).2 fun W hW ↦ ?_
  have h' := (isIso_sectionMap_iff s).1 hs W (hW.trans h)
  have e : restrictSection (homOfLE hW) (restrictSection (homOfLE h) s) =
      restrictSection (homOfLE (hW.trans h)) s := by
    unfold restrictSection
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl
  change Function.Bijective (fun r : Γ(T, W) ↦
    r • restrictSection (homOfLE hW) (restrictSection (homOfLE h) s))
  rw [e]
  exact h'

private theorem isIso_app_of_matching_frames {T : Scheme.{u}} {K L : T.Modules} (f : K ⟶ L)
    {U V : T.Opens} (h : V ≤ U) {s : Γ(K, U)} {t : Γ(L, U)}
    (hs : IsIso (sectionMap s)) (ht : IsIso (sectionMap t)) (he : f.app U s = t) :
    IsIso (f.app V) := by
  have hs' := (isIso_sectionMap_iff s).1 hs V h
  have ht' := (isIso_sectionMap_iff t).1 ht V h
  have hcomm : f.app V (restrictSection (homOfLE h) s) = restrictSection (homOfLE h) t :=
    (PresheafOfModules.naturality_apply f.val (homOfLE h).op s).trans
      (congrArg (restrictSection (homOfLE h)) he)
  apply (ConcreteCategory.isIso_iff_bijective _).2
  apply (hs'.of_comp_iff _).mp
  convert ht' using 1
  funext r
  exact (f.app_smul r _).trans (congrArg (r • ·) hcomm)

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
/-- Identify the inverse Cartier line with the conormal by its images on local equations. -/
theorem inverseCartier_conormalIso_conditional
    (mapToConormal_with_chart : mapToConormal_with_chartType.{u}) :
    inverseCartier_conormalIsoType.{u} := by
  intro X W _ a _ I hI D hD L e hframes
  let J := I.comap a
  let b := thickeningι J 1 ≫ a
  let K := (Scheme.Modules.pullback b).obj (associatedModule (-D))
  let v := inverseCartier_toUnit hD
  have hv (U : X.Opens) (s : Γ(associatedModule (-D), U)) : I.subschemeι.app U (v.app U s) = 0 := by
    let d := toAssociatedModule (-D)
    have : IsIso d := toAssociatedModule_isIso (-D)
    let E := (PresheafOfModules.evaluation X.ringCatSheaf.obj (op U)).map d
    obtain ⟨r, hr⟩ := (ConcreteCategory.bijective_of_isIso E).2 s
    change d.app (op U) r = s at hr
    rw [← hr, inverseCartier_toUnit_apply hD r]
    exact inverseCartier_regular_mem hD r
  obtain ⟨f, hchart⟩ := mapToConormal_with_chart a I v hv e
  have hlocal (U : X.affineOpens) [Nonempty U.1] (V : W.affineOpens)
      (h : V.1 ≤ a ⁻¹ᵁ U.1) (r : Γ(X, U.1)) (hr : r ∈ nonZeroDivisors _)
      (hspan : I.ideal U = Ideal.span {r}) :
      ∃ s : FractionalSection (-D) U.1,
        let w : Γ(associatedModule (-D), U.1) := (toAssociatedModule (-D)).app (op U.1) s
        let h' : (thickeningι J 1) ⁻¹ᵁ V.1 ≤ b ⁻¹ᵁ U.1 := fun _ hx ↦ h hx
        let s' : Γ(K, (thickeningι J 1) ⁻¹ᵁ V.1) :=
          restrictSection (homOfLE h') (LineBundles.pullbackSection b w)
        let t := restrictSection (homOfLE h') (pullSection f w)
        (∀ x : U.1, fractionalValue s x = X.germToFunctionField U.1 r) ∧
        IsIso (sectionMap s') ∧ IsIso (sectionMap t) ∧ f.app _ s' = t ∧
        layerChartValue J e V.1 t = (thickeningι J 2).app V.1 (a.appLE U.1 V.1 h r) := by
    let d : X.functionFieldˣ := Units.mk0 (X.germToFunctionField U.1 r)
      (fun hz ↦ (mem_nonZeroDivisors_iff_ne_zero.mp hr)
        (X.germToFunctionField_injective U.1 (hz.trans (map_zero _).symm)))
    obtain ⟨s, hs, hfr⟩ := CartierAndWeilDivisors.fractionalFrame X (-D) U.1 d⁻¹
      (neg_hasEquation (hD U r hr hspan))
    have hs' (x : U.1) : fractionalValue s x = X.germToFunctionField U.1 r := by
      simpa only [inv_inv, d, Units.val_mk0] using hs x
    have hvr : v.app U.1 ((toAssociatedModule (-D)).app (op U.1) s) = r := by
      rw [inverseCartier_toUnit_apply hD s]
      apply section_eq_of_field_values
      intro x
      rw [inverseCartier_regular_value, hs']
      exact (X.algebraMap_germ_eq_germToFunctionField x.2 r).symm
    let w : Γ(associatedModule (-D), U.1) := (toAssociatedModule (-D)).app (op U.1) s
    let h' : (thickeningι J 1) ⁻¹ᵁ V.1 ≤ b ⁻¹ᵁ U.1 := fun _ hx ↦ h hx
    let s' := restrictSection (homOfLE h') (LineBundles.pullbackSection b w)
    let t := restrictSection (homOfLE h') (pullSection f w)
    have htf := hchart U.1 V.1 h w
    dsimp only at htf
    change layerChartValue J e V.1 t = _ at htf
    rw [hvr] at htf
    obtain ⟨hreg, heq⟩ := (flatPullbackCartierEquations_conditional a I hI).2 U V h r hr hspan
    obtain ⟨t', ht', htval⟩ := hframes V _ hreg heq
    have htt : t = t' := layerChartValue_injective J e V.1 (htf.trans htval.symm)
    have hmap : f.app ((thickeningι J 1) ⁻¹ᵁ V.1) s' = t := by
      have hh : f.app (b ⁻¹ᵁ U.1) (LineBundles.pullbackSection b w) = pullSection f w := by
        unfold pullSection LineBundles.pullbackSection
        rw [Adjunction.homEquiv_unit]
        rfl
      exact (PresheafOfModules.naturality_apply f.val (homOfLE h').op _).trans
        (congrArg (restrictSection (homOfLE h')) hh)
    have ht : IsIso (sectionMap t) := by
      rw [htt]
      exact ht'
    exact ⟨s, hs', restrict_frame h' (pullback_frame b w hfr), ht, hmap, htf⟩
  have fIso : IsIso f := by
    apply isIso_of_locally_app
    intro x
    let wx := thickeningι J 1 x
    obtain ⟨U, hx, r, hr, hspan⟩ := hI (a wx)
    let : Nonempty U.1 := ⟨⟨a wx, hx⟩⟩
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
      W.isBasis_affineOpens.exists_subset_of_mem_open (show wx ∈ a ⁻¹ᵁ U.1 from hx) (a ⁻¹ᵁ U.1).2
    obtain ⟨s, _, hs, ht, hmap, _⟩ := hlocal U ⟨V, hV⟩ hVU r hr hspan
    exact ⟨(thickeningι J 1) ⁻¹ᵁ V, hxV, fun _ hW ↦ isIso_app_of_matching_frames f hW hs ht hmap⟩
  refine ⟨@asIso _ _ _ _ f fIso, ?_⟩
  intro U _ V h r hr hspan
  obtain ⟨s, hs, _, ht, _, hval⟩ := hlocal U V h r hr hspan
  exact ⟨s, _, hs, ht, rfl, hval⟩

end ConormalIso

section CartierDual

open LineBundleSpecs

/-- Cancel the positive line in the Picard group to obtain the dual comparison. -/
theorem pullback_cartier_dual_conditional
    (pullback_cartier_inverse : pullback_cartier_inverseType.{u}) :
    pullback_cartier_dualType.{u} := by
  intro X T _ b D
  let N := LineBundles.pullbackLineBundle b
    ⟨associatedModule (-D), CartierAndWeilDivisors.associatedLine X (-D)⟩
  let M := LineBundles.pullbackLineBundle b
    ⟨associatedModule D, CartierAndWeilDivisors.associatedLine X D⟩
  have h : picClass N * picClass M = (1 : Pic T) :=
    Quotient.sound (pullback_cartier_inverse b D)
  have h' : picClass N = (picClass M)⁻¹ := by
    calc
      picClass N = (picClass N * picClass M) * (picClass M)⁻¹ := by simp [mul_assoc]
      _ = (picClass M)⁻¹ := by rw [h, one_mul]
  exact @Quotient.exact _ (lineBundleIso T) N (LineBundles.dualLineBundle M) h'

end CartierDual

end SchemeFoundations.CartierConormalFrameTransport

universe v8_closure_cf58abcd0ac15b56_u0
theorem _root_.«SchemeFoundations».«CartierConormalFrameTransport».«flatPullbackCartierEquations» : _root_.«Specs».«SchemeFoundations».«CartierConormalFrameTransport».«flatPullbackCartierEquationsType».{v8_closure_cf58abcd0ac15b56_u0} :=
  @_root_.«SchemeFoundations».«CartierConormalFrameTransport».«flatPullbackCartierEquations_conditional».{v8_closure_cf58abcd0ac15b56_u0}
theorem _root_.«SchemeFoundations».«CartierConormalFrameTransport».«inverseCartier_conormalIso» : _root_.«Specs».«SchemeFoundations».«CartierConormalFrameTransport».«inverseCartier_conormalIsoType».{v8_closure_cf58abcd0ac15b56_u0} :=
  @_root_.«SchemeFoundations».«CartierConormalFrameTransport».«inverseCartier_conormalIso_conditional».{v8_closure_cf58abcd0ac15b56_u0} (@_root_.«SchemeFoundations».«CartierSquareZeroChartTransport».«mapToConormal_with_chart».{v8_closure_cf58abcd0ac15b56_u0})
theorem _root_.«SchemeFoundations».«CartierConormalFrameTransport».«pullback_cartier_dual» : _root_.«Specs».«SchemeFoundations».«CartierConormalFrameTransport».«pullback_cartier_dualType».{v8_closure_cf58abcd0ac15b56_u0} :=
  @_root_.«SchemeFoundations».«CartierConormalFrameTransport».«pullback_cartier_dual_conditional».{v8_closure_cf58abcd0ac15b56_u0} (@_root_.«SchemeFoundations».«ContractedCurveCartierDegree».«pullback_cartier_inverse».{v8_closure_cf58abcd0ac15b56_u0})

import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CartierDivisorRestrictionSequences
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierAndWeilDivisors
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTwistingLine
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AcyclicPushforwardCohomology
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.LocallySurjective
import Mathlib.CategoryTheory.Abelian.ShortExact
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped AlgebraicGeometry TensorProduct

universe u

namespace SchemeFoundations.CartierDivisorRestrictionSequences

noncomputable section

set_option linter.style.haveILetI false

open Specs.SchemeFoundations.CartierDivisorRestrictionSequences
open DivisorSpecs LineBundleSpecs
open Specs.SchemeFoundations.RepresentableProjectivePoints (pullSection)

open private nonvanishing_criterion tensor_frame tensorSection_smul isIso_sectionMap_iff
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private fractional_stalk_of_representative from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierAndWeilDivisors
open private pullback_frame_bijective restrictModule_refl from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTwistingLine

private lemma effectiveSection_frame {X : Scheme.{u}} [IsIntegral X] {E : Scheme.{u}}
    (i : E ⟶ X) (hI : IsEffectiveCartier i.ker) (D : CartierDiv X)
    (hD : RepresentsEffective ⟨i.ker, hI⟩ D)
    (s : FractionalSection D ⊤) (hs : ∀ x, fractionalValue s x = 1)
    (U : X.affineOpens) [Nonempty U.1] (a : Γ(X, U.1))
    (ha : a ∈ nonZeroDivisors Γ(X, U.1)) (hg : i.ker.ideal U = Ideal.span {a}) :
    ∃ b : Section (associatedModule D) U.1, IsIso (sectionMap b) ∧
      restrictSection (M := associatedModule D) (homOfLE le_top)
        ((toAssociatedModule D).app (op ⊤) s) = a • b := by
  let f := Units.mk0 (X.germToFunctionField U.1 a) (fun h ↦
    (mem_nonZeroDivisors_iff_ne_zero.mp ha)
      (X.germToFunctionField_injective U.1 (h.trans (map_zero _).symm)))
  obtain ⟨b, hb, hframe⟩ := CartierAndWeilDivisors.fractionalFrame X D U.1 f (hD U a ha hg)
  refine ⟨(toAssociatedModule D).app (op U.1) b, hframe, ?_⟩
  let r : U.1 ⟶ ⊤ := homOfLE le_top
  have hrel : (fractionalPresheaf D).map r.op s = a • b := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    change fractionalValue s (r x) = sectionInField x a * fractionalValue b x
    rw [hs, hb, show sectionInField x a = (f : X.functionField) from
      X.algebraMap_germ_eq_germToFunctionField x.2 a, Units.mul_inv]
  calc
    _ = (toAssociatedModule D).app (op U.1) ((fractionalPresheaf D).map r.op s) :=
      (PresheafOfModules.naturality_apply (toAssociatedModule D) r.op s).symm
    _ = _ := by rw [hrel]; exact ((toAssociatedModule D).app (op U.1)).hom.map_smul a b

/-- The canonical section of the line of the effective divisor, represented by the
fractional section one, generates precisely on the complement of the closed curve. -/
theorem effectiveDivisorSection
    {X E : Scheme.{u}} [IsIntegral X] (i : E ⟶ X) [IsClosedImmersion i]
    (hI : IsEffectiveCartier i.ker) (D : CartierDiv X)
    (hD : RepresentsEffective ⟨i.ker, hI⟩ D) :
    ∃ s : FractionalSection D ⊤, (∀ x, fractionalValue s x = 1) ∧
      (nonvanishing (M := associatedModule D) (U := ⊤)
        ((toAssociatedModule D).app (op (⊤ : X.Opens)) s) : Set X) =
        (Set.range i)ᶜ := by
  classical
  have eqn (U : X.affineOpens) [Nonempty U.1] (a : Γ(X, U.1))
      (ha : a ∈ nonZeroDivisors Γ(X, U.1)) (hg : i.ker.ideal U = Ideal.span {a}) :
      ∃ f : X.functionFieldˣ, (f : X.functionField) = X.germToFunctionField U.1 a ∧
        HasEquation D U.1 f := by
    let f := Units.mk0 (X.germToFunctionField U.1 a) (fun h ↦
      (mem_nonZeroDivisors_iff_ne_zero.mp ha)
        (X.germToFunctionField_injective U.1 (h.trans (map_zero _).symm)))
    exact ⟨f, rfl, hD U a ha hg⟩
  have h1 (x : X) : InFractionalStalk D x 1 := by
    obtain ⟨U, hx, a, ha, hg⟩ := hI x
    letI : Nonempty U.1 := ⟨⟨x, hx⟩⟩
    obtain ⟨f, hf, hD'⟩ := eqn U a ha hg
    have h := fractional_stalk_of_representative D x f (hD' ⟨x, hx⟩).symm (X.presheaf.germ U.1 x hx a)
    rw [X.algebraMap_germ_eq_germToFunctionField, ← hf, Units.inv_mul] at h
    exact h
  let one : FractionalSection D ⊤ := ⟨⟨fun _ ↦ 1, IsLocallyConstant.const 1⟩, fun x ↦ h1 x⟩
  let s : Section (associatedModule D) ⊤ := (toAssociatedModule D).app (op ⊤) one
  refine ⟨one, fun _ ↦ rfl, Set.ext fun x ↦ ?_⟩
  obtain ⟨U, hx, a, ha, hg⟩ := hI x
  letI : Nonempty U.1 := ⟨⟨x, hx⟩⟩
  obtain ⟨b, hb, hcomp⟩ := effectiveSection_frame i hI D hD one (fun _ ↦ rfl) U a ha hg
  have hrestr : restrictSection (homOfLE le_top) s =
      a • restrictSection (homOfLE (le_rfl : U.1 ≤ U.1)) b := by
    simpa only [LineBundles.restrictSection_self] using hcomp
  refine (nonvanishing_criterion (CartierAndWeilDivisors.associatedLine X D)
    s b hb le_top le_rfl a hrestr x hx).trans ?_
  have hsupp : (i.ker.support : Set X) = Set.range i := by
    rw [i.support_ker, i.isClosedEmbedding.isClosed_range.closure_eq]
  change x ∈ X.basicOpen a ↔ x ∉ Set.range i
  rw [← hsupp]
  change x ∈ X.basicOpen a ↔ ¬ x ∈ i.ker.support
  rw [i.ker.mem_support_iff_of_mem hx, hg, X.zeroLocus_span, X.zeroLocus_singleton]
  simp

/-- On a trivializing affine open of a line bundle, restriction to an effective
Cartier subscheme has kernel generated by the local equation times the frame. -/
theorem affineRestriction_exact
    {X E : Scheme.{u}} (i : E ⟶ X) [IsClosedImmersion i]
    (U : X.affineOpens) (a : Γ(X, U.1)) (ha : a ∈ nonZeroDivisors Γ(X, U.1))
    (hU : i.ker.ideal U = Ideal.span {a})
    {M : X.Modules} (t : Section M U.1) (ht : IsIso (sectionMap t)) :
    Function.Injective (fun b : Γ(X, U.1) ↦ (a * b) • t) ∧
      (∀ s : Section M U.1, pullSection i s = 0 ↔ ∃ b : Γ(X, U.1), (a * b) • t = s) ∧
      Function.Surjective (pullSection i (M := M) (V := U.1)) := by
  have hs := (isIso_sectionMap_iff t).mp ht U.1 le_rfl
  have ht' : Function.Bijective (fun b : Γ(X, U.1) ↦ b • t) := by
    simpa only [LineBundles.restrictSection_self] using hs
  have hpre := pullback_frame_bijective i t ht (le_refl (i ⁻¹ᵁ U.1))
  have hp : Function.Bijective (fun b : Γ(E, i ⁻¹ᵁ U.1) ↦ b • pullSection i t) := by
    have hpb : Function.Bijective
        (fun b : Γ(E, i ⁻¹ᵁ U.1) ↦ b • LineBundles.pullbackSection i t) := by
      simpa only [restrictModule_refl] using hpre
    exact hpb
  have hker : RingHom.ker (i.app U.1).hom = Ideal.span {a} :=
    (i.ker_apply U).symm.trans hU
  refine ⟨?_, ?_, ?_⟩
  · intro b c heq
    apply sub_eq_zero.mp
    apply (mem_nonZeroDivisors_iff_left.mp ha)
    rw [mul_sub, ht'.injective heq, sub_self]
  · intro s
    obtain ⟨c, rfl⟩ := ht'.surjective s
    rw [show pullSection i (c • t) = i.app U.1 c • pullSection i t from
      ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M).app_smul c t]
    have h₀ : (i.app U.1 c) • pullSection i t = 0 ↔ c ∈ RingHom.ker (i.app U.1).hom := by
      rw [← zero_smul (Γ(E, i ⁻¹ᵁ U.1)) (pullSection i t)]
      exact hp.injective.eq_iff
    rw [h₀, hker, Ideal.mem_span_singleton]
    exact ⟨fun ⟨b, hb⟩ ↦ ⟨b, congrArg (fun r : Γ(X, U.1) ↦ r • t) hb.symm⟩,
      fun ⟨b, hb⟩ ↦ ⟨b, (ht'.injective hb).symm⟩⟩
  · intro s
    obtain ⟨r, hr⟩ := hp.surjective s
    obtain ⟨c, hc⟩ := i.app_surjective _ U.2 r
    refine ⟨c • t, ?_⟩
    calc
      _ = i.app U.1 c • pullSection i t :=
        ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M).app_smul c t
      _ = _ := by rw [hc]; exact hr

abbrev sectionPower := @Specs.SchemeFoundations.CartierDivisorRestrictionSequences.sectionPower
abbrev twist := @Specs.SchemeFoundations.CartierDivisorRestrictionSequences.twist

private theorem tensorPower_line {X : Scheme.{u}} {B : X.Modules} (hB : IsLineBundle B) :
    ∀ m, IsLineBundle (tensorPower B m)
  | 0 => LineBundles.unitIsLineBundle X
  | m + 1 => LineBundles.tensorIsLineBundle X _ _ (tensorPower_line hB m) hB

private lemma unit_one_frame {X : Scheme.{u}} (U : X.Opens) :
    IsIso (sectionMap (M := unit X) (1 : Γ(X, U))) := by
  apply (isIso_sectionMap_iff _).mpr
  intro V hV
  change Function.Bijective (fun r : Γ(X, V) ↦ r * X.presheaf.map (homOfLE hV).op 1)
  rw [map_one]
  constructor
  · intro x y h
    simpa only [mul_one] using h
  · intro r
    exact ⟨r, mul_one r⟩

theorem sectionPower_nonvanishing : sectionPower_nonvanishingType.{u} := by
  intro X B hB t m hm
  have h (n : ℕ) :
      nonvanishing (sectionPower t (n + 1)) = nonvanishing t := by
    induction n with
    | zero =>
      let one : Section (unit X) (⊤ : X.Opens) := (1 : Γ(X, ⊤))
      have ht : nonvanishing one = ⊤ := by
        apply top_unique
        apply le_sSup
        refine ⟨le_rfl, ?_⟩
        simpa only [LineBundles.restrictSection_self] using (unit_one_frame (X := X) ⊤)
      exact (LineBundles.nonvanishing_tensor (LineBundles.unitIsLineBundle X) hB one t).trans
        (by change nonvanishing one ⊓ nonvanishing t = _; rw [ht, top_inf_eq])
    | succ n ih =>
      exact (LineBundles.nonvanishing_tensor (tensorPower_line hB (n + 1)) hB
        (sectionPower t (n + 1)) t).trans (by change nonvanishing (sectionPower t (n + 1)) ⊓ nonvanishing t = _; rw [ih, inf_idem])
  cases m with
  | zero => omega
  | succ n => exact h n

theorem twist_line : twist_lineType.{u} := by
  intro X _ L D hL j
  exact LineBundles.tensorIsLineBundle X _ _ hL
    (tensorPower_line (CartierAndWeilDivisors.associatedLine X D) j)

theorem twist_zero : twist_zeroType.{u} := by
  intro X _ L D
  exact ⟨LineBundles.tensorUnitRight L⟩


section BasisExactness

open TopCat.Presheaf

private abbrev underlying (X : Scheme.{u}) : X.Modules ⥤ TopCat.Sheaf Ab X :=
  SheafOfModules.toSheaf X.ringCatSheaf

private instance (X : Scheme.{u}) : (underlying X).Additive where
  map_add := by intros; rfl

private lemma shortExact_of_basis {X : Scheme.{u}} {A B C : X.Modules}
    (f : A ⟶ B) (g : B ⟶ C) {basis : Set X.Opens} (hbasis : Opens.IsBasis basis)
    (hlocal : ∀ U ∈ basis, Function.Injective (f.app U) ∧
      Function.Exact (f.app U) (g.app U) ∧ Function.Surjective (g.app U)) :
    ∃ w : f ≫ g = 0, (ShortComplex.mk f g w).ShortExact := by
  let F := underlying X
  letI : F.Faithful := inferInstanceAs (SheafOfModules.toSheaf.{u} X.ringCatSheaf).Faithful
  letI : F.Additive := inferInstanceAs (underlying X).Additive
  let a := F.map f
  let b := F.map g
  have ha (U : X.Opens) (hu : U ∈ basis) : Function.Injective (a.hom.app (op U)) :=
    (hlocal U hu).1
  have hab (U : X.Opens) (hu : U ∈ basis) :
      Function.Exact (a.hom.app (op U)) (b.hom.app (op U)) := (hlocal U hu).2.1
  have hb (U : X.Opens) (hu : U ∈ basis) : Function.Surjective (b.hom.app (op U)) :=
    (hlocal U hu).2.2
  have hab₀ : a ≫ b = 0 := by
    apply CategoryTheory.Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro s
    change b.hom.app U (a.hom.app U s) = 0
    apply section_ext (F.obj C) U.unop
    intro x hx
    obtain ⟨V, hV, hxV, hVU⟩ := Opens.isBasis_iff_nbhd.mp hbasis hx
    let r := homOfLE hVU
    rw [← (F.obj C).presheaf.germ_res_apply r x hxV, ← (F.obj C).presheaf.germ_res_apply r x hxV]
    rw [← b.hom.naturality_apply r.op, ← a.hom.naturality_apply r.op]
    rw [map_zero, (hab V hV _).mpr ⟨_, rfl⟩]
  have w : f ≫ g = 0 := F.map_injective (by rw [F.map_comp, F.map_zero]; exact hab₀)
  refine ⟨w, ShortExact.reflects_shortExact_of_faithful F ?_⟩
  change (ShortComplex.mk a b _).ShortExact
  apply ShortComplex.ShortExact.mk'
  · apply (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact _).mpr
    intro x
    apply (ShortComplex.ab_exact_iff_function_exact _).mpr
    intro z
    let stalk := TopCat.Presheaf.stalkFunctor Ab.{u} x
    change stalk.map b.hom z = 0 ↔ z ∈ Set.range (stalk.map a.hom)
    constructor
    · obtain ⟨U, hxU, hU, s, rfl⟩ :=
        exists_mem_germ_eq_of_isBasis hbasis (F.obj B).obj x z
      intro hs
      rw [stalkFunctor_map_germ_apply] at hs
      have hs' : (F.obj C).presheaf.germ U x hxU (b.hom.app (op U) s) =
          (F.obj C).presheaf.germ U x hxU 0 := hs.trans (map_zero _).symm
      obtain ⟨V, hxV, hV, hVU, _, hv⟩ :=
        germ_eq_of_isBasis hbasis (F.obj C).obj x hxU hxU hs'
      rw [← b.hom.naturality_apply, map_zero] at hv
      obtain ⟨t, ht⟩ := (hab V hV _).mp hv
      refine ⟨(F.obj A).presheaf.germ V x hxV t, ?_⟩
      rw [stalkFunctor_map_germ_apply, ht, (F.obj B).presheaf.germ_res_apply]
    · rintro ⟨t, rfl⟩
      have he : stalk.map a.hom ≫ stalk.map b.hom = 0 := by
        let G := TopCat.Sheaf.forget Ab (X : TopCat) ⋙ stalk
        exact (G.map_comp a b).symm.trans ((congrArg G.map hab₀).trans (G.map_zero _ _))
      exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom he) t
  · apply (mono_iff_stalk_mono a).mpr
    intro x
    exact (AddCommGrpCat.mono_iff_injective _).mpr
      (stalkFunctor_map_injective_of_isBasis hbasis ha x)
  · apply (TopCat.Sheaf.isLocallySurjective_iff_epi b).mp
    rw [isLocallySurjective_iff]
    intro U t x hx
    obtain ⟨V, hV, hxV, hVU⟩ := Opens.isBasis_iff_nbhd.mp hbasis hx
    exact ⟨V, hVU, hb V hV _, hxV⟩

end BasisExactness

section Multiplication

open MonoidalCategory
open private extendPresheaf extendPresheaf_fac sheafifyAdj CommModules
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

private lemma tensorUnitRight_section {X : Scheme.{u}} (M : X.Modules) (U : X.Opens)
    (s : Section M U) (r : Γ(X, U)) :
    (LineBundles.tensorUnitRight M).hom.app U (tensorSection M (unit X) U s r) = r • s := by
  letI : MonoidalCategory (CommModules X) :=
    PresheafOfModulesOfCommRing.monoidalCategory (R := X.presheaf)
  let a : tensorPresheaf M (unit X) ⟶ M.val := (ρ_ (show CommModules X from M.val)).hom
  have h : (LineBundles.tensorUnitRight M).hom = extendPresheaf a :=
    (Adjunction.homEquiv_counit (sheafifyAdj X) (tensorPresheaf M (unit X)) M a).symm
  have hfac := extendPresheaf_fac a
  rw [h]
  exact congr($(hfac).app (op U) (s ⊗ₜ[Γ(X, U)] r))

private def multiplyBySection {X : Scheme.{u}} (M : X.Modules) {B : X.Modules}
    (t : Section B ⊤) : M ⟶ tensor M B :=
  (LineBundles.tensorUnitRight M).inv ≫
    LineBundles.tensorMap (𝟙 M)
      ((show SheafOfModules X.ringCatSheaf from B).unitHomEquiv.symm (globalSectionFamily B t))

private lemma multiplyBySection_app {X : Scheme.{u}} (M : X.Modules) {B : X.Modules}
    (t : Section B ⊤) (U : X.Opens) (s : Section M U) :
    (multiplyBySection M t).app U s =
      tensorSection M B U s (restrictSection (homOfLE le_top) t) := by
  let e := LineBundles.tensorUnitRight M
  have h : e.hom.app U (tensorSection M (unit X) U s (1 : Γ(X, U))) = s :=
    (tensorUnitRight_section M U s 1).trans (one_smul _ _)
  let u : unit X ⟶ B :=
    (show SheafOfModules X.ringCatSheaf from B).unitHomEquiv.symm (globalSectionFamily B t)
  have he : e.inv.app U s = tensorSection M (unit X) U s (1 : Γ(X, U)) :=
    (congrArg (e.inv.app U) h.symm).trans
      (congr($(e.hom_inv_id).app U (tensorSection M (unit X) U s (1 : Γ(X, U)))))
  calc
    _ = (LineBundles.tensorMap (𝟙 M) u).app U
        (tensorSection M (unit X) U s (1 : Γ(X, U))) :=
      congrArg ((LineBundles.tensorMap (𝟙 M) u).app U) he
    _ = tensorSection M B U ((𝟙 M : M ⟶ M).app U s) (u.app U (1 : Γ(X, U))) :=
      LineBundles.tensorMap_section (𝟙 M) u U s (1 : Γ(X, U))
    _ = _ := by
      change tensorSection M B U s ((1 : Γ(X, U)) • restrictSection (homOfLE le_top) t) = _
      rw [one_smul]


open private pTensor associated sheafify sheafifyUnit sheafifyIso
  tensorSheafifyLeftIso tensorSheafifyRightIso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

local instance {X : Scheme.{u}} : MonoidalCategory X.PresheafOfModules :=
  PresheafOfModulesOfCommRing.monoidalCategory (R := X.presheaf)

private lemma sheafify_map_apply {X : Scheme.{u}} {P Q : X.PresheafOfModules} (a : P ⟶ Q)
    (U : X.Opens) (v : P.obj (op U)) :
    ((sheafify X).map a).val.app (op U) ((sheafifyUnit P).app (op U) v) =
      (sheafifyUnit Q).app (op U) (a.app (op U) v) := by
  have h := (sheafifyAdj X).unit.naturality a
  exact (congr($(h).app (op U) v)).symm

private lemma sheafifyTensorLeft_section {X : Scheme.{u}}
    (P : X.PresheafOfModules) (M : X.Modules) (U : X.Opens)
    (a : P.obj (op U)) (b : Section M U) :
    (tensorSheafifyLeftIso P M).hom.app U
      ((sheafifyUnit (pTensor P M.val)).app (op U) (a ⊗ₜ[Γ(X, U)] b)) =
      tensorSection (associated P) M U ((sheafifyUnit P).app (op U) a) b :=
  sheafify_map_apply (MonoidalCategory.tensorHom (sheafifyUnit P) (𝟙 M.val)) U
    (a ⊗ₜ[Γ(X, U)] b)

private lemma sheafifyTensorRight_section {X : Scheme.{u}}
    (M : X.Modules) (P : X.PresheafOfModules) (U : X.Opens)
    (a : Section M U) (b : P.obj (op U)) :
    (tensorSheafifyRightIso M P).hom.app U
      ((sheafifyUnit (pTensor M.val P)).app (op U) (a ⊗ₜ[Γ(X, U)] b)) =
      tensorSection M (associated P) U a ((sheafifyUnit P).app (op U) b) := by
  let braid := BraidedCategory.braiding (show CommModules X from M.val) (show CommModules X from P)
  let ψ := LineBundles.tensorSymmetry (associated P) M
  calc
    _ = ψ.hom.app U ((tensorSheafifyLeftIso P M).hom.app U
        ((sheafifyUnit (pTensor P M.val)).app (op U) (b ⊗ₜ[Γ(X, U)] a))) :=
      congrArg (fun v ↦ ψ.hom.app U ((tensorSheafifyLeftIso P M).hom.app U v))
        (sheafify_map_apply braid.hom U (a ⊗ₜ[Γ(X, U)] b))
    _ = ψ.hom.app U (tensorSection (associated P) M U ((sheafifyUnit P).app (op U) b) a) :=
      congrArg (ψ.hom.app U) (sheafifyTensorLeft_section P M U b a)
    _ = tensorSection M (associated P) U a ((sheafifyUnit P).app (op U) b) :=
      sheafify_map_apply (BraidedCategory.braiding
        (show CommModules X from (associated P).val) (show CommModules X from M.val)).hom U
        (((sheafifyUnit P).app (op U) b) ⊗ₜ[Γ(X, U)] a)

private lemma tensorAssociator_section {X : Scheme.{u}} (L M N : X.Modules)
    (U : X.Opens) (a : Section L U) (b : Section M U) (c : Section N U) :
    (LineBundles.tensorAssociator L M N).hom.app U
      (tensorSection (tensor L M) N U (tensorSection L M U a b) c) =
      tensorSection L (tensor M N) U a (tensorSection M N U b c) := by
  let e := tensorSheafifyLeftIso (tensorPresheaf L M) N
  let m := sheafifyIso (α_ L.val M.val N.val)
  let f := tensorSheafifyRightIso L (tensorPresheaf M N)
  let z := (sheafifyUnit (pTensor (tensorPresheaf L M) N.val)).app (op U)
    ((a ⊗ₜ[Γ(X, U)] b) ⊗ₜ[Γ(X, U)] c)
  have hleft : e.hom.app U z =
      tensorSection (tensor L M) N U (tensorSection L M U a b) c :=
    sheafifyTensorLeft_section (tensorPresheaf L M) N U (a ⊗ₜ[Γ(X, U)] b) c
  have hcancel : e.inv.app U (tensorSection (tensor L M) N U (tensorSection L M U a b) c) = z :=
    (congrArg (e.inv.app U) hleft.symm).trans (congr($(e.hom_inv_id).app U z))
  calc
    _ = f.hom.app U (m.hom.app U z) := congrArg (fun v ↦ f.hom.app U (m.hom.app U v)) hcancel
    _ = f.hom.app U ((sheafifyUnit (pTensor L.val (tensorPresheaf M N))).app (op U)
        (a ⊗ₜ[Γ(X, U)] (b ⊗ₜ[Γ(X, U)] c))) :=
      congrArg (f.hom.app U) (sheafify_map_apply (α_ L.val M.val N.val).hom U
        ((a ⊗ₜ[Γ(X, U)] b) ⊗ₜ[Γ(X, U)] c))
    _ = _ := sheafifyTensorRight_section L (tensorPresheaf M N) U a (b ⊗ₜ[Γ(X, U)] c)


end Multiplication

section RestrictionSequence

private lemma frame_bijective {X : Scheme.{u}} {M : X.Modules} {U : X.Opens}
    (s : Section M U) (hs : IsIso (sectionMap s)) :
    Function.Bijective (fun a : Γ(X, U) ↦ a • s) := by
  simpa only [LineBundles.restrictSection_self] using (isIso_sectionMap_iff s).mp hs U le_rfl

theorem restrictionSequence : restrictionSequenceType.{u} := by
  intro X E hX i hi hI D hD s hs L hL j
  let _ := hX
  let _ := hi
  let B := associatedModule D
  let P := tensorPower B j
  let t : Section B ⊤ := (toAssociatedModule D).app (op ⊤) s
  let f : twist L D j ⟶ twist L D (j + 1) :=
    multiplyBySection (twist L D j) t ≫ (LineBundles.tensorAssociator L P B).hom
  let g := (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app (twist L D (j + 1))
  have hf (U : X.Opens) (l : Section L U) (b : Section P U) :
      f.app U (tensorSection L P U l b) =
        tensorSection L (tensor P B) U l
          (tensorSection P B U b (restrictSection (homOfLE le_top) t)) := by
    calc
      _ = (LineBundles.tensorAssociator L P B).hom.app U
          (tensorSection (tensor L P) B U (tensorSection L P U l b)
            (restrictSection (homOfLE le_top) t)) :=
        congrArg ((LineBundles.tensorAssociator L P B).hom.app U)
          (multiplyBySection_app (twist L D j) t U (tensorSection L P U l b))
      _ = _ := tensorAssociator_section L P B U l b (restrictSection (homOfLE le_top) t)
  let basis : Set X.Opens := {U | Function.Injective (f.app U) ∧
    Function.Exact (f.app U) (g.app U) ∧ Function.Surjective (g.app U)}
  have hbasis : Opens.IsBasis basis := by
    apply Opens.isBasis_iff_nbhd.mpr
    intro W x hxW
    have hP : IsLineBundle P := tensorPower_line (CartierAndWeilDivisors.associatedLine X D) j
    obtain ⟨V, hxV, ⟨eL⟩, ⟨eP⟩⟩ := LineBundles.commonFrame hL hP x
    obtain ⟨V', hxV', a', ha', hgen'⟩ := hI x
    obtain ⟨U₀, hU₀, hxU₀, hle⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
      (show x ∈ W ⊓ V ⊓ V'.1 from ⟨⟨hxW, hxV⟩, hxV'⟩)
    let U : X.affineOpens := ⟨U₀, hU₀⟩
    have hUV' : U.1 ≤ V'.1 := hle.trans inf_le_right
    have hUV : U.1 ≤ V := hle.trans (inf_le_left.trans inf_le_right)
    letI : Nonempty U.1 := ⟨⟨x, hxU₀⟩⟩
    letI : Nonempty V'.1 := ⟨⟨x, hxV'⟩⟩
    let a : Γ(X, U.1) := X.presheaf.map (homOfLE hUV').op a'
    have hgen : i.ker.ideal U = Ideal.span {a} := by
      rw [← i.ker.map_ideal (U := U) (V := V') hUV', hgen', Ideal.map_span, Set.image_singleton]
      rfl
    have ha : a ∈ nonZeroDivisors Γ(X, U.1) := by
      have he : X.germToFunctionField U.1 a = X.germToFunctionField V'.1 a' := by
        rw [← X.algebraMap_germ_eq_germToFunctionField hxU₀,
          ← X.algebraMap_germ_eq_germToFunctionField hxV']
        exact congrArg (algebraMap (X.presheaf.stalk x) X.functionField)
          (X.presheaf.germ_res_apply (homOfLE hUV') x hxU₀ a')
      apply mem_nonZeroDivisors_iff_ne_zero.mpr
      intro hz
      rw [hz, map_zero] at he
      exact (mem_nonZeroDivisors_iff_ne_zero.mp ha')
        (X.germToFunctionField_injective V'.1 (he.symm.trans (map_zero _).symm))
    let l := (LineBundles.sectionEquiv L U.1).symm (LineBundles.restrictFrame hUV eL).inv
    let b := (LineBundles.sectionEquiv P U.1).symm (LineBundles.restrictFrame hUV eP).inv
    have hl : IsIso (sectionMap l) := by
      change IsIso ((LineBundles.sectionEquiv L U.1) l)
      rw [Equiv.apply_symm_apply]
      infer_instance
    have hb : IsIso (sectionMap b) := by
      change IsIso ((LineBundles.sectionEquiv P U.1) b)
      rw [Equiv.apply_symm_apply]
      infer_instance
    obtain ⟨c, hc, htc⟩ := effectiveSection_frame i hI D hD s hs U a ha hgen
    let v : Section (twist L D j) U.1 := tensorSection L P U.1 l b
    let v' : Section (twist L D (j + 1)) U.1 :=
      tensorSection L (tensor P B) U.1 l (tensorSection P B U.1 b c)
    have hv : IsIso (sectionMap v) := tensor_frame hl hb
    have hv' : IsIso (sectionMap v') := tensor_frame hl (tensor_frame hb hc)
    have hfv : f.app U.1 v = a • v' := by
      change f.app U.1 (tensorSection L P U.1 l b) = _
      rw [hf, htc]
      have hinner : tensorSection P B U.1 b (a • c) =
          a • tensorSection P B U.1 b c := by
        simpa only [one_smul, one_mul] using tensorSection_smul U.1 (1 : Γ(X, U.1)) a b c
      change tensorSection L (tensor P B) U.1 l (tensorSection P B U.1 b (a • c)) =
        a • tensorSection L (tensor P B) U.1 l (tensorSection P B U.1 b c)
      calc
        _ = tensorSection L (tensor P B) U.1 l (a • tensorSection P B U.1 b c) :=
          congrArg (tensorSection L (tensor P B) U.1 l) hinner
        _ = _ := by
          simpa only [one_smul, one_mul] using
            tensorSection_smul U.1 (1 : Γ(X, U.1)) a l (tensorSection P B U.1 b c)
    have hcoord (r : Γ(X, U.1)) : f.app U.1 (r • v) = (a * r) • v' := by
      calc
        _ = r • f.app U.1 v := Scheme.Modules.Hom.app_smul f r v
        _ = _ := by rw [hfv, smul_smul, mul_comm]
    obtain ⟨hinj, hker, hsurj⟩ := affineRestriction_exact i U a ha hgen v' hv'
    refine ⟨U.1, ⟨?_, ?_, hsurj⟩, hxU₀, hle.trans (inf_le_left.trans inf_le_left)⟩
    · intro y z he
      obtain ⟨r, rfl⟩ := (frame_bijective v hv).surjective y
      obtain ⟨r', rfl⟩ := (frame_bijective v hv).surjective z
      change f.app U.1 (r • v) = f.app U.1 (r' • v) at he
      rw [hcoord, hcoord] at he
      rw [hinj he]
    · intro y
      change pullSection i y = 0 ↔ y ∈ Set.range (f.app U.1)
      refine (hker y).trans ?_
      constructor
      · rintro ⟨r, rfl⟩
        exact ⟨r • v, hcoord r⟩
      · rintro ⟨z, rfl⟩
        obtain ⟨r, rfl⟩ := (frame_bijective v hv).surjective z
        exact ⟨r, (hcoord r).symm⟩
  obtain ⟨w, hw⟩ := shortExact_of_basis f g hbasis (fun _ hU ↦ hU)
  exact ⟨f, w, hf, hw, fun _ ↦ rfl⟩

end RestrictionSequence


section Cohomology

open Specs.SchemeFoundations.DerivedSchemeSections
open Specs.SchemeFoundations.AcyclicPushforwardCohomology
open _root_.SchemeFoundations.DerivedSchemeSections (inverseImageScalars)

theorem pushedRestriction_H1 : pushedRestriction_H1Type.{u} := by
  intro k _ X E _ p i hi N hN
  let P := Scheme.Modules.pushforward i
  obtain ⟨hlim, hcolim⟩ := CoherentModules.closed_pushforward_exact i
  letI : PreservesFiniteLimits P := hlim
  letI : PreservesFiniteColimits P := hcolim
  have hacyclic (q : ℕ) (hq : 0 < q) : IsZero ((higherDirectImageValue i q).obj N) := by
    let I := InjectiveResolution.of N
    have hI : I.cocomplex.ExactAt q :=
      (quasiIsoAt_iff_exactAt I.ι q (by
        cases q with
        | zero => omega
        | succ n => exact CochainComplex.exactAt_succ_single_obj _ _)).mp inferInstance
    refine IsZero.of_iso ?_ (I.isoRightDerivedObj P q)
    exact (P.map_isZero ((HomologicalComplex.exactAt_iff_isZero_homology _ _).mp hI)).of_iso
      ((I.cocomplex.sc q).mapHomologyIso P)
  obtain ⟨L, _, hrow, _⟩ := AcyclicPushforwardCohomology.leray i (⊤ : X.Opens)
  let row := (rowEdgeValue i ⊤ L 1).app N
  letI : IsIso row := hrow N hacyclic 1
  have hsub : Subsingleton ↥((baseCohomologyValue (i ≫ p) ⊤ 1).obj N) :=
    ModuleCat.isZero_iff_subsingleton.mp hN
  have htarget : IsZero ((inverseImageScalars i ⊤).obj
      ((cohomologyValue (i ⁻¹ᵁ (⊤ : X.Opens)) 1).obj N)) :=
    ModuleCat.isZero_iff_subsingleton.mpr hsub
  have hsource : IsZero ((cohomologyValue (⊤ : X.Opens) 1).obj (P.obj N)) :=
    htarget.of_iso (asIso row)
  have hsub' : Subsingleton ↥((cohomologyValue (⊤ : X.Opens) 1).obj (P.obj N)) :=
    ModuleCat.isZero_iff_subsingleton.mp hsource
  exact ModuleCat.isZero_iff_subsingleton.mpr hsub'

end Cohomology

end

end SchemeFoundations.CartierDivisorRestrictionSequences

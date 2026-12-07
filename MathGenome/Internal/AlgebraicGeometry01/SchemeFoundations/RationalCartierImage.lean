import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RationalCartierImage
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierAndWeilDivisors
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open SchemeFoundations.DivisorSpecs
open SchemeFoundations.LineBundleSpecs
open Specs.SchemeFoundations.BlowupOfIdeal (imageIdeal)
open Specs.SchemeFoundations.ConormalDifferentialSequence (pullSection)
open Specs.SchemeFoundations.SmoothCenterBlowupCanonical (onSections)
open Specs.SchemeFoundations.RationalCartierImage

open scoped Pointwise

universe u

namespace SchemeFoundations.RationalCartierImage

noncomputable section

variable {X Y : Scheme.{u}}

set_option backward.isDefEq.respectTransparency false in
/-- Restriction transports the affine image across the open immersion's ring isomorphism. -/
theorem restrictAffineImage : RestrictAffineImage.{u} := by
  intro Z Y i _ L N q J n P e hq V
  let W : Y.affineOpens := ⟨i ''ᵁ V.1, V.2.image_of_isOpenImmersion i⟩
  let σ : Γ(Z, V.1) →+* Γ(Y, W.1) := (i.appIso V.1).inv.hom
  have hσ : Function.Bijective σ := ConcreteCategory.bijective_of_isIso (i.appIso V.1).inv
  have hJ : ((imageIdeal J i).ideal V ^ n).map σ = J.ideal W ^ n := by
    rw [Ideal.map_pow, show (imageIdeal J i).ideal V = (J.ideal W).comap σ from
      J.ideal_comap_of_isOpenImmersion i V, Ideal.map_comap_of_surjective σ hσ.2]
  let Q := e.hom ≫ (Scheme.Modules.restrictFunctor i).map q
  have hE : Function.Surjective (e.hom.app V.1) :=
    (ConcreteCategory.bijective_of_isIso (e.hom.app V.1)).2
  -- The restriction's section isomorphism is the identity on the underlying group.
  -- Its scalar action is restriction of scalars along σ.
  have hR (x : Γ(N.restrict i, V.1)) :
      x ∈ LinearMap.range (onSections Q V.1) ↔
        (show Γ(N, W.1) from x) ∈ LinearMap.range (onSections q W.1) := by
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨e.hom.app V.1 s, rfl⟩
    · rintro ⟨s, hs⟩
      obtain ⟨t, rfl⟩ := hE s
      exact ⟨t, hs⟩
  apply le_antisymm
  · intro x hx
    have hx' := (hR x).mp hx
    rw [hq W] at hx'
    refine Submodule.smul_induction_on hx' (fun a ha s _ ↦ ?_) (fun _ _ ↦ Submodule.add_mem _)
    obtain ⟨r, hr, rfl⟩ := (Ideal.mem_map_iff_of_surjective σ hσ.2).mp (hJ ▸ ha)
    exact Submodule.smul_mem_smul hr (Submodule.mem_top (R := Γ(Z, V.1)))
  · apply Submodule.smul_le.mpr
    intro r hr s _
    apply (hR _).mpr
    rw [hq W]
    have hr' : σ r ∈ J.ideal W ^ n := hJ ▸ Ideal.mem_map_of_mem σ hr
    exact Submodule.smul_mem_smul hr' (Submodule.mem_top (R := Γ(Y, W.1)))

open private frameStalkEquiv germ_restrict germ_smul isIso_sectionMap_iff
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private pullback_frame from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierAndWeilDivisors

private lemma generic_mem [IsIntegral X] {U : X.Opens} {x : X} (hx : x ∈ U) :
    genericPoint X ∈ U :=
  ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr
    (by simpa using (show (U : Set X).Nonempty from ⟨x, hx⟩))

private lemma exists_frame {M : X.Modules} (hM : IsLineBundle M) (x : X) :
    ∃ (U : X.Opens) (_ : x ∈ U) (m : Γ(M, U)), IsIso (sectionMap m) := by
  obtain ⟨U, hx, ⟨e⟩⟩ := hM x
  let b := SchemeFoundations.LineBundles.sectionEquiv M U
  refine ⟨U, hx, b.symm e.inv, ?_⟩
  change IsIso (b (b.symm e.inv))
  rw [Equiv.apply_symm_apply]
  infer_instance

private lemma restrict_frame {M : X.Modules} {U V : X.Opens} (h : V ≤ U)
    (m : Γ(M, U)) (hm : IsIso (sectionMap m)) :
    IsIso (sectionMap (restrictSection (homOfLE h) m)) := by
  apply (isIso_sectionMap_iff _).mpr
  intro W hWV
  have he : homOfLE hWV ≫ homOfLE h = homOfLE (hWV.trans h) := Subsingleton.elim _ _
  have hres (s : Γ(M, U)) :
      restrictSection (homOfLE hWV) (restrictSection (homOfLE h) s) =
        restrictSection (homOfLE (hWV.trans h)) s := by
    simp only [restrictSection, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, he]
  simpa only [hres] using (isIso_sectionMap_iff m).mp hm W (hWV.trans h)

private lemma frame_section_bijective {M : X.Modules} {V : X.Opens} (m : Γ(M, V))
    (hm : IsIso (sectionMap m)) : Function.Bijective (fun r : Γ(X, V) ↦ r • m) := by
  have h := (isIso_sectionMap_iff m).mp hm V le_rfl
  have he : (homOfLE le_rfl : V ⟶ V) = 𝟙 _ := Subsingleton.elim _ _
  have hr : restrictSection (homOfLE le_rfl) m = m := by
    change M.presheaf.map (homOfLE le_rfl : V ⟶ V).op m = m
    rw [he, op_id]
    exact congrArg (fun g : Γ(M, V) ⟶ Γ(M, V) ↦ g m) (M.presheaf.map_id (op V))
  simpa only [hr] using h

private lemma principal_image_coefficient {R L N : Type*} [CommRing R]
    [AddCommGroup L] [Module R L] [AddCommGroup N] [Module R N]
    (q : L →ₗ[R] N) (m : L) (v : N) (b a : R)
    (hm : Function.Surjective (fun r : R ↦ r • m))
    (hv : Function.Bijective (fun r : R ↦ r • v))
    (h : q m = b • v)
    (hq : LinearMap.range q = Ideal.span {a} • (⊤ : Submodule R N)) :
    Ideal.span {b} = Ideal.span {a} := by
  ext r
  rw [Ideal.mem_span_singleton, Ideal.mem_span_singleton]
  have hb : b ∣ r ↔ r • v ∈ LinearMap.range q := by
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨s • m, by rw [map_smul, h, smul_smul, mul_comm s b]⟩
    · rintro ⟨w, hw⟩
      obtain ⟨s, rfl⟩ := hm w
      rw [map_smul, h, smul_smul, mul_comm s b] at hw
      exact ⟨s, hv.1 hw.symm⟩
  have ha : a ∣ r ↔ r • v ∈ Ideal.span {a} • (⊤ : Submodule R N) := by
    rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨s • v, Submodule.mem_top, (smul_smul a s v)⟩
    · rintro ⟨w, _, hw⟩
      obtain ⟨s, rfl⟩ := hv.2 w
      rw [smul_smul] at hw
      exact ⟨s, hv.1 hw.symm⟩
  exact hb.trans (hq ▸ ha.symm)

section Integral

variable [IsIntegral X] [IsIntegral Y]
variable (f : Y ⟶ X) [IsDominant f] {M : X.Modules} {N : Y.Modules}
variable (q : (Scheme.Modules.pullback f).obj M ⟶ N)

omit [IsIntegral X] [IsDominant f] in
set_option backward.isDefEq.respectTransparency false in
private lemma exists_comparison_frames (hM : IsLineBundle M) (hN : IsLineBundle N)
    (J : Y.IdealSheafData) (n : ℕ) (hJ : IsEffectiveCartier J) (hq : HasAffineImage q J n)
    (y : Y) :
    ∃ (U : X.Opens) (_ : f y ∈ U) (m : Γ(M, U)) (_ : IsIso (sectionMap m))
      (V : Y.affineOpens) (_ : y ∈ V.1) (hVU : V.1 ≤ f ⁻¹ᵁ U)
      (v : Γ(N, V.1)) (_ : IsIso (sectionMap v))
      (a : Γ(Y, V.1)) (_ : a ∈ nonZeroDivisors Γ(Y, V.1))
      (_ : J.ideal V = Ideal.span {a}) (e : Γ(Y, V.1)ˣ),
      q.app V.1 (restrictSection (homOfLE hVU) (pullSection f M U m)) =
        (a ^ n * (e : Γ(Y, V.1))) • v := by
  obtain ⟨U, hyU, m, hm⟩ := exists_frame hM (f y)
  obtain ⟨T, hyT, t, ht⟩ := exists_frame hN y
  obtain ⟨W, hyW, g, hg, hW⟩ := hJ y
  let P := (f ⁻¹ᵁ U) ⊓ T ⊓ W.1
  have hyP : y ∈ P := ⟨⟨hyU, hyT⟩, hyW⟩
  obtain ⟨A, hA, hyA, hAP⟩ := Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens hyP
  let V : Y.affineOpens := ⟨A, hA⟩
  let : Nonempty A := ⟨⟨y, hyA⟩⟩
  let : Nonempty W.1 := ⟨⟨y, hyW⟩⟩
  let hVU : A ≤ f ⁻¹ᵁ U := hAP.trans (inf_le_left.trans inf_le_left)
  let hVT : A ≤ T := hAP.trans (inf_le_left.trans inf_le_right)
  let i : A ⟶ W.1 := homOfLE (hAP.trans inf_le_right)
  let a : Γ(Y, A) := Y.presheaf.map i.op g
  have ha : a ∈ nonZeroDivisors Γ(Y, A) := by
    refine mem_nonZeroDivisors_iff_ne_zero.mpr fun hz ↦ ?_
    exact (mem_nonZeroDivisors_iff_ne_zero.mp hg)
      (map_injective_of_isIntegral Y i (hz.trans (map_zero (Y.presheaf.map i.op).hom).symm))
  have heq : J.ideal V = Ideal.span {a} := by
    rw [← J.map_ideal' (U := V) (V := W) i.op, hW, Ideal.map_span, Set.image_singleton]
  let v := restrictSection (homOfLE hVT) t
  have hv : IsIso (sectionMap v) := restrict_frame hVT t ht
  let w := restrictSection (homOfLE hVU) (pullSection f M U m)
  have hw : IsIso (sectionMap w) := restrict_frame hVU _ (pullback_frame f m hm)
  obtain ⟨b, hb⟩ := (frame_section_bijective v hv).2 (q.app A w)
  have hqA := hq V
  rw [heq, Ideal.span_singleton_pow] at hqA
  have hh := principal_image_coefficient (onSections q A) w v b (a ^ n)
    (frame_section_bijective w hw).2 (frame_section_bijective v hv) hb.symm hqA
  obtain ⟨e, he⟩ := Ideal.span_singleton_eq_span_singleton.mp hh.symm
  exact ⟨U, hyU, m, hm, V, hyA, hVU, v, hv, a, ha, heq, e, hb.symm.trans (by rw [he])⟩

private lemma frame_coefficient {U : X.Opens} (hη : genericPoint X ∈ U)
    (m : Γ(M, U)) (hm : IsIso (sectionMap m)) (τ : RationalSection M) (hτ : τ ≠ 0) :
    ∃ a : X.functionFieldˣ, τ = (a : X.functionField) • germ (genericPoint X) hη m := by
  let e := frameStalkEquiv m hm (genericPoint X) hη
  obtain ⟨a, ha⟩ := e.surjective τ
  have ha' : a ≠ 0 := by
    intro h
    rw [h, map_zero] at ha
    exact hτ ha.symm
  exact ⟨Units.mk0 a ha', ha.symm⟩

set_option backward.isDefEq.respectTransparency false in
private lemma generic_coefficient (F : RationalSection M ⟶ RationalSection N)
    (hF : ∀ (r : X.functionField) (τ : RationalSection M),
      F (r • τ) = functionFieldPullback f r • F τ)
    (hg : ∀ (U : X.Opens) (hη : genericPoint X ∈ U) (m : Γ(M, U)),
      let hη' : genericPoint Y ∈ f ⁻¹ᵁ U := by simpa [generic_image f] using hη
      F (germ (genericPoint X) hη m) =
        germ (genericPoint Y) hη' (q.app (f ⁻¹ᵁ U) (pullSection f M U m)))
    {U : X.Opens} {V : Y.Opens} [Nonempty V] (hVU : V ≤ f ⁻¹ᵁ U)
    (hη : genericPoint X ∈ U) (hηV : genericPoint Y ∈ V)
    (m : Γ(M, U)) (v : Γ(N, V)) (b : Γ(Y, V))
    (h : q.app V (restrictSection (homOfLE hVU) (pullSection f M U m)) = b • v)
    (r : X.functionField) :
    F (r • germ (genericPoint X) hη m) =
      (functionFieldPullback f r * Y.germToFunctionField V b) • germ (genericPoint Y) hηV v := by
  rw [hF, hg]
  let i : V ⟶ f ⁻¹ᵁ U := homOfLE hVU
  let w := pullSection f M U m
  have hn : q.app V (restrictSection i w) =
      restrictSection i (q.app (f ⁻¹ᵁ U) w) :=
    congrArg (fun k : Γ((Scheme.Modules.pullback f).obj M, f ⁻¹ᵁ U) ⟶ Γ(N, V) ↦ k w)
      (q.mapPresheaf.naturality i.op)
  have he : germ (genericPoint Y) (hVU hηV) (q.app (f ⁻¹ᵁ U) w) =
      Y.germToFunctionField V b • germ (genericPoint Y) hηV v := by
    calc
      _ = germ (genericPoint Y) hηV (restrictSection i (q.app (f ⁻¹ᵁ U) w)) :=
        (germ_restrict (q.app (f ⁻¹ᵁ U) w) i (genericPoint Y) hηV).symm
      _ = germ (genericPoint Y) hηV (q.app V (restrictSection i w)) :=
        congrArg (germ (genericPoint Y) hηV) hn.symm
      _ = _ := (congrArg (germ (genericPoint Y) hηV) h).trans (germ_smul v b _ _)
  rw [he]
  exact (mul_smul _ _ _).symm

private lemma equationClass_unit {V : Y.Opens} [Nonempty V]
    (y : V) (e : Γ(Y, V)ˣ) :
    equationClass y.1 (Units.map (Y.germToFunctionField V).hom.toMonoidHom e) = 1 := by
  apply (QuotientGroup.eq_one_iff _).mpr
  let e' := Units.map (Y.presheaf.germ V y.1 y.2).hom.toMonoidHom e
  refine ⟨e', Units.ext ?_⟩
  exact Y.algebraMap_germ_eq_germToFunctionField y.2 (e : Γ(Y, V))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 500000 in
/-- The generic pullback is nonzero and its Cartier divisor acquires the ideal-power term. -/
theorem divisorOfPullback : DivisorOfPullback.{u} := by
  intro X Y _ _ f _ M N hM hN q J n hJ hq F hF hg E p hE hp τ hτ
  constructor
  · let y := genericPoint Y
    obtain ⟨U, hyU, m, hm, V, hyV, hVU, v, hv, a, ha, _, e, he⟩ :=
      exists_comparison_frames f q hM hN J n hJ hq y
    let : Nonempty V.1 := ⟨⟨y, hyV⟩⟩
    let hη := generic_mem hyU
    obtain ⟨r, hr⟩ := frame_coefficient hη m hm τ hτ
    rw [hr, generic_coefficient f q F hF hg hVU hη hyV m v _ he]
    have hbK : Y.germToFunctionField V.1 (a ^ n * (e : Γ(Y, V.1))) ≠ 0 := by
      intro hz
      have h0 := Y.germToFunctionField_injective V.1
        (hz.trans (map_zero (Y.germToFunctionField V.1).hom).symm)
      exact (mul_ne_zero (pow_ne_zero _ (mem_nonZeroDivisors_iff_ne_zero.mp ha)) e.ne_zero) h0
    have hϕ : functionFieldPullback f (r : X.functionField) ≠ 0 :=
      (map_ne_zero (functionFieldPullback f)).mpr r.ne_zero
    have hf : germ (genericPoint Y) hyV v ≠ 0 := by
      let B := frameStalkEquiv v hv (genericPoint Y) hyV
      intro hz
      apply one_ne_zero (α := Y.functionField) (B.injective ?_)
      change (1 : Y.functionField) • germ (genericPoint Y) hyV v =
        (0 : Y.functionField) • germ (genericPoint Y) hyV v
      simpa only [one_smul, zero_smul] using hz
    exact smul_ne_zero (mul_ne_zero hϕ hbK) hf
  · intro D D' hD hD'
    apply Additive.toMul.injective
    apply Subtype.ext
    funext x
    obtain ⟨U, hxU, m, hm, V, hxV, hVU, v, hv, a, ha, hgen, e, he⟩ :=
      exists_comparison_frames f q hM hN J n hJ hq x.1
    let : Nonempty V.1 := ⟨⟨x.1, hxV⟩⟩
    let hη := generic_mem hxU
    let hηV := generic_mem hxV
    obtain ⟨r, hr, hDr⟩ := hD U hη m hm
    obtain ⟨s, hs, hDs⟩ := hD' V.1 hηV v hv
    let ar : Y.functionFieldˣ := Units.map (functionFieldPullback f).toMonoidHom r
    let aK : Y.functionFieldˣ := Units.mk0 (Y.germToFunctionField V.1 a)
      (fun h ↦ (mem_nonZeroDivisors_iff_ne_zero.mp ha)
        (Y.germToFunctionField_injective V.1 (h.trans (map_zero _).symm)))
    let eK : Y.functionFieldˣ := Units.map (Y.germToFunctionField V.1).hom.toMonoidHom e
    have hτ' : F τ = (↑(ar * aK ^ n * eK) : Y.functionField) •
        germ (genericPoint Y) hηV v := by
      rw [hr, generic_coefficient f q F hF hg hVU hη hηV m v _ he]
      congr 1
      change functionFieldPullback f (r : X.functionField) *
          (Y.germToFunctionField V.1).hom (a ^ n * (e : Γ(Y, V.1))) =
        functionFieldPullback f (r : X.functionField) *
          (Y.germToFunctionField V.1).hom a ^ n * (Y.germToFunctionField V.1).hom e
      rw [map_mul, map_pow, mul_assoc]
    have hcoeff : s = ar * aK ^ n * eK :=
      Units.ext ((frameStalkEquiv v hv (genericPoint Y) hηV).injective (hs.symm.trans hτ'))
    have hDx : (p D).toMul.val x = equationClass x.1 ar :=
      hp D U r hDr ⟨x.1, hVU hxV⟩
    have hEx : E.toMul.val x = equationClass x.1 aK := hE V a ha hgen ⟨x.1, hxV⟩
    have hD'x : D'.toMul.val x = equationClass x.1 s := hDs ⟨x.1, hxV⟩
    have hunit : equationClass x.1 eK = 1 := equationClass_unit ⟨x.1, hxV⟩ e
    change D'.toMul.val x = (p D).toMul.val x * (E.toMul.val x) ^ n
    rw [hD'x, hDx, hEx, hcoeff, map_mul, map_mul, map_pow, hunit]
    exact mul_one (equationClass x.1 ar * equationClass x.1 aK ^ n)

open SchemeFoundations.CartierAndWeilDivisors
  (effectiveCartierToCartier effectiveToCartier pullbackCartier pullbackCartier_equation)

private lemma effectiveCartier_eq {J : Y.IdealSheafData} (hJ : IsEffectiveCartier J)
    {E : CartierDiv Y} (hE : HasEffectiveEquations J E) :
    E = effectiveCartierToCartier ⟨J, hJ⟩ := by
  classical
  apply Additive.toMul.injective
  apply Subtype.ext
  funext x
  let V := (hJ x.1).choose
  let hx := (hJ x.1).choose_spec.choose
  let a := (hJ x.1).choose_spec.choose_spec.choose
  have ha := (hJ x.1).choose_spec.choose_spec.choose_spec.1
  have hgen := (hJ x.1).choose_spec.choose_spec.choose_spec.2
  let : Nonempty V.1 := ⟨⟨x.1, hx⟩⟩
  exact hE V a ha hgen ⟨x.1, hx⟩

/-- The shared effective-divisor and dominant-pullback maps satisfy the equation hypotheses
of `divisorOfPullback`. -/
theorem cartierComparisonEquations {J : Y.IdealSheafData} (hJ : IsEffectiveCartier J) :
    HasEffectiveEquations J (effectiveCartierToCartier ⟨J, hJ⟩) ∧
      HasPullbackEquations f (pullbackCartier f) := by
  obtain ⟨toCartier, hEq⟩ := effectiveToCartier Y
  let I : EffectiveCartier Y := ⟨J, hJ⟩
  have hE : HasEffectiveEquations J (toCartier I) := hEq I
  refine ⟨?_, pullbackCartier_equation f⟩
  rw [← effectiveCartier_eq hJ hE]
  exact hE

end Integral

end

end SchemeFoundations.RationalCartierImage

import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_05_Divisors
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_04_Charts
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_05_Clear
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Order
open scoped AlgebraicGeometry BigOperators

namespace JointGeometry.PlaneCurveClear

open Specs.JointGeometry.PlaneCurve
open Specs.JointGeometry.PlaneCurveClear
open Specs.SchemeFoundations.ProjTwistingLine (restrictModule restrictRing)
open private pullback_frame_bijective restrictModule_smul restrictModule_comp restrictModule_add from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTwistingLine

set_option linter.style.haveILetI false

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem germ_restrict {X : Scheme} [IsIntegral X] {U V : X.Opens}
    [Nonempty U] [Nonempty V] (h : V ≤ U) (r : Γ(X, U)) :
    X.germToFunctionField V (X.presheaf.map (homOfLE h).op r) =
      X.germToFunctionField U r :=
  X.presheaf.germ_res_apply (homOfLE h) _ _ r

-- On a Jacobson scheme, any point of an open specializes to a closed point
-- in that open. A representative around the closed point also represents the
-- function on a neighborhood of the first point.
private theorem exists_section_of_closed_stalks {X : Scheme} [IsIntegral X] [JacobsonSpace X]
    (U : X.Opens) [Nonempty U] (f : X.functionField)
    (hf : ∀ x ∈ U, IsClosed ({x} : Set X) →
      f ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range) :
    ∃ a : Γ(X, U), X.germToFunctionField U a = f := by
  classical
  have hlocal (x : U) : ∃ (V : X.Opens) (_ : V ≤ U) (_ : x.val ∈ V),
      ∃ (a : Γ(X, V)) (_ : Nonempty V), X.germToFunctionField V a = f := by
    have hc : (closure ({x.val} : Set X) ∩ (U : Set X)).Nonempty :=
      ⟨x.val, subset_closure (Set.mem_singleton _), x.property⟩
    obtain ⟨y, ⟨hyx, hyU⟩, hy⟩ := nonempty_inter_closedPoints hc
      (isClosed_closure.isLocallyClosed.inter U.isOpen.isLocallyClosed)
    obtain ⟨b, hb⟩ := hf y hyU hy
    obtain ⟨V, hVU, hyV, a, ha⟩ := X.presheaf.exists_le_germ_eq b hyU
    have hxy : x.val ⤳ y := specializes_iff_mem_closure.mpr hyx
    have hxV := hxy.mem_open V.isOpen hyV
    letI : Nonempty V := ⟨⟨y, hyV⟩⟩
    refine ⟨V, hVU, hxV, a, ‹Nonempty V›, ?_⟩
    rw [← X.algebraMap_germ_eq_germToFunctionField hyV, ha, hb]
  choose V hVU hxV a hV ha using hlocal
  let Q : TopCat.Sheaf CommRingCat (X : TopCat) := X.sheaf
  obtain ⟨r, hr, -⟩ := Q.existsUnique_gluing' V U (fun x => homOfLE (hVU x)) (by
    intro x hx
    exact Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩) a (by
    intro i j
    let W := V i ⊓ V j
    by_cases h : Nonempty W
    · letI : Nonempty W := h
      letI := hV i
      letI := hV j
      apply X.germToFunctionField_injective W
      change X.germToFunctionField W (X.presheaf.map (homOfLE inf_le_left).op (a i)) =
        X.germToFunctionField W (X.presheaf.map (homOfLE inf_le_right).op (a j))
      rw [germ_restrict, germ_restrict, ha, ha]
    · have he : W = ⊥ := by
        ext x
        exact ⟨fun hx => (h ⟨⟨x, hx⟩⟩).elim, fun hx => hx.elim⟩
      haveI : Subsingleton Γ(X, W) := he.symm ▸ inferInstanceAs (Subsingleton Γ(X, ⊥))
      change (X.presheaf.map _ (a i) : Γ(X, W)) = X.presheaf.map _ (a j)
      exact Subsingleton.elim _ _)
  obtain ⟨x⟩ := ‹Nonempty U›
  letI := hV x
  refine ⟨r, ?_⟩
  exact (germ_restrict (hVU x) r).symm.trans
    ((congrArg (fun q : Γ(X, V x) => X.germToFunctionField (V x) q) (hr x)).trans (ha x))

private theorem order_coheight (C : Data ℚ) [IsIntegral (scheme C)]
    (P : ClosedPoint C) [IsDiscreteValuationRing (localRing C P)] :
    coheight P.val = 1 := by
  exact WithBot.coe_injective ((ringKrullDim_stalk_eq_coheight P.val).symm.trans
    (IsDiscreteValuationRing.ringKrullDim_eq_one _))

private theorem order_nonneg_iff_regular (C : Data ℚ) [IsIntegral (scheme C)]
    (hC : IsSmooth C) (P : ClosedPoint C) [IsDiscreteValuationRing (localRing C P)]
    (f : functionField C) (hf : f ≠ 0) :
    0 ≤ functionOrder C hC P f ↔ f ∈ (algebraMap (localRing C P) (functionField C)).range := by
  letI : Smooth (structureMap C) := hC
  letI := LocallyOfFiniteType.isLocallyNoetherian (structureMap C)
  let R := localRing C P
  let K := functionField C
  let v := IsDiscreteValuationRing.maximalIdeal R
  have hc := order_coheight C P
  have dim : Ring.KrullDimLE 1 ↑R := krullDimLE_of_coheight_le hc.le
  change 0 ≤ Scheme.ord f P.val ↔ _
  rw [Scheme.le_ord_iff hc hf]
  change 1 ≤ Ring.ordFrac R f ↔ _
  rw [Ring.ordFrac_eq_valuation_inv]
  have hv : v.valuation K f ≠ 0 := (v.valuation K).ne_zero_iff.mpr hf
  rw [one_le_inv₀ hv.bot_lt]
  constructor
  · intro h
    apply IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one K
    intro w
    have hw : w = v := by
      apply IsDedekindDomain.HeightOneSpectrum.ext
      exact IsLocalRing.eq_maximalIdeal (w.isPrime.isMaximal w.ne_bot)
    rwa [hw]
  · rintro ⟨r, rfl⟩
    exact v.valuation_le_one r

private theorem chart_cover (C : Data ℚ) (M : Comparison) :
    (⨆ i, modelOpen C M i) = ⊤ := by
  simpa only [modelOpen_eq] using (JointGeometry.PlaneCurveCharts.chartCover C).2

private theorem frame_on (C : Data ℚ) (M : Comparison) (m : ℤ) (i : Fin 3)
    {W : (scheme C).Opens} (h : W ≤ modelOpen C M i) :
    Function.Bijective (fun a : Γ(scheme C, W) => a • restrictModule h (chartFrame C M m i)) :=
  pullback_frame_bijective (modelInclusion C M) (ambientFrame M m i) (M.T.isFrame i m) h

private theorem globalCoefficient_frame (C : Data ℚ) (M : Comparison) (m : ℤ) (i : Fin 3)
    (s : Γ(twist C M m, ⊤)) :
    globalCoefficient C M m i s • chartFrame C M m i = restrictModule le_top s :=
  JointGeometry.PlaneCurve.chartCoefficient_smul_frame C M m i _

private theorem coefficient_on (C : Data ℚ) (M : Comparison) (m : ℤ) (i : Fin 3)
    {W : (scheme C).Opens} (h : W ≤ modelOpen C M i) (s : Γ(twist C M m, ⊤)) :
    restrictRing h (globalCoefficient C M m i s) • restrictModule h (chartFrame C M m i) =
      restrictModule le_top s := by
  rw [← restrictModule_smul, globalCoefficient_frame, restrictModule_comp]

private theorem coefficient_transition_on (C : Data ℚ) [IsIntegral (scheme C)]
    (M : Comparison) (m : ℤ) (i j : Fin 3) {W : (scheme C).Opens}
    [Nonempty (modelOpen C M i)] [Nonempty (modelOpen C M j)] [Nonempty W]
    (hi : W ≤ modelOpen C M i) (hj : W ≤ modelOpen C M j) :
    ∃ r : Γ(scheme C, W), IsUnit r ∧ ∀ u : Γ(twist C M m, ⊤),
      genericCoefficient C M m i u = genericCoefficient C M m j u *
        (scheme C).germToFunctionField W r := by
  obtain ⟨r, hr⟩ := (frame_on C M m i hi).surjective (restrictModule hj (chartFrame C M m j))
  obtain ⟨v, hv⟩ := (frame_on C M m j hj).surjective (restrictModule hi (chartFrame C M m i))
  change r • restrictModule hi (chartFrame C M m i) = _ at hr
  change v • restrictModule hj (chartFrame C M m j) = _ at hv
  have er : v * r = 1 := (frame_on C M m i hi).injective (by
    rw [mul_smul, hr, hv, one_smul])
  refine ⟨r, isUnit_iff_exists_inv.mpr ⟨v, (mul_comm _ _).trans er⟩, fun u => ?_⟩
  have e := (coefficient_on C M m i hi u).trans (coefficient_on C M m j hj u).symm
  rw [← hr, smul_smul] at e
  have eq := congrArg ((scheme C).germToFunctionField W |>.hom)
    ((frame_on C M m i hi).injective e)
  simpa only [genericCoefficient, restrictRing, map_mul, germ_restrict] using eq

private theorem coefficient_transition (C : Data ℚ) [IsIntegral (scheme C)]
    (M : Comparison) (m : ℤ) (i j : Fin 3)
    [Nonempty (modelOpen C M i)] [Nonempty (modelOpen C M j)] :
    ∃ r : functionField C, ∀ u : Γ(twist C M m, ⊤),
      genericCoefficient C M m i u = genericCoefficient C M m j u * r := by
  let W := modelOpen C M i ⊓ modelOpen C M j
  letI : Nonempty W := ⟨⟨genericPoint (scheme C), ⟨
    ((genericPoint_spec (scheme C)).mem_open_set_iff (modelOpen C M i).isOpen).mpr
      (by simpa using (inferInstance : Nonempty (modelOpen C M i))),
    ((genericPoint_spec (scheme C)).mem_open_set_iff (modelOpen C M j).isOpen).mpr
      (by simpa using (inferInstance : Nonempty (modelOpen C M j)))⟩⟩⟩
  obtain ⟨r, _, hr⟩ := coefficient_transition_on C M m i j
    (W := W) inf_le_left inf_le_right
  exact ⟨(scheme C).germToFunctionField W r, hr⟩

private theorem ratio_chart_independent (C : Data ℚ) [IsIntegral (scheme C)]
    (M : Comparison) (m : ℤ) (i j : Fin 3)
    [Nonempty (modelOpen C M i)] [Nonempty (modelOpen C M j)]
    (s t : Γ(twist C M m, ⊤))
    (hsi : genericCoefficient C M m i s ≠ 0) (hsj : genericCoefficient C M m j s ≠ 0) :
    genericCoefficient C M m i t / genericCoefficient C M m i s =
      genericCoefficient C M m j t / genericCoefficient C M m j s := by
  obtain ⟨r, h⟩ := coefficient_transition C M m i j
  apply (div_eq_div_iff hsi hsj).mpr
  rw [h s, h t]
  ring

private theorem glue_multiple (C : Data ℚ) [IsIntegral (scheme C)] (M : Comparison)
    (m : ℤ) (s : Γ(twist C M m, ⊤)) (f : functionField C)
    (a : ∀ i, Γ(scheme C, modelOpen C M i))
    (ha : ∀ i [Nonempty (modelOpen C M i)],
      (scheme C).germToFunctionField (modelOpen C M i) (a i) =
        f * genericCoefficient C M m i s) :
    ∃ t : Γ(twist C M m, ⊤), ∀ i, globalCoefficient C M m i t = a i := by
  let F : TopCat.Sheaf Ab (scheme C : TopCat) := ⟨(twist C M m).presheaf, (twist C M m).isSheaf⟩
  obtain ⟨t, ht, -⟩ := F.existsUnique_gluing' (modelOpen C M) ⊤ (fun _ => homOfLE le_top)
    (chart_cover C M).ge (fun i => a i • chartFrame C M m i) (by
    intro i j
    let W := modelOpen C M i ⊓ modelOpen C M j
    let hi : W ≤ modelOpen C M i := inf_le_left
    let hj : W ≤ modelOpen C M j := inf_le_right
    change restrictModule hi (a i • chartFrame C M m i) =
      restrictModule hj (a j • chartFrame C M m j)
    rw [restrictModule_smul, restrictModule_smul]
    obtain ⟨r, hr⟩ := (frame_on C M m i hi).surjective (restrictModule hj (chartFrame C M m j))
    rw [← hr, smul_smul]
    apply congrArg (· • restrictModule hi (chartFrame C M m i))
    by_cases hW : Nonempty W
    · letI := hW
      letI : Nonempty (modelOpen C M i) := hW.map (fun x => ⟨x.val, hi x.property⟩)
      letI : Nonempty (modelOpen C M j) := hW.map (fun x => ⟨x.val, hj x.property⟩)
      have e := (coefficient_on C M m i hi s).trans (coefficient_on C M m j hj s).symm
      rw [← hr, smul_smul] at e
      have er := (frame_on C M m i hi).injective e
      have eg : genericCoefficient C M m i s =
          genericCoefficient C M m j s * (scheme C).germToFunctionField W r := by
        have eq := congrArg ((scheme C).germToFunctionField W |>.hom) er
        simpa only [genericCoefficient, restrictRing, map_mul, germ_restrict] using eq
      apply (scheme C).germToFunctionField_injective W
      change ((scheme C).germToFunctionField W).hom _ = ((scheme C).germToFunctionField W).hom _
      rw [map_mul, restrictRing, restrictRing]
      rw [show ((scheme C).germToFunctionField W).hom
        ((scheme C).presheaf.map (homOfLE hi).op (a i)) = _ from
          (germ_restrict hi (a i)).trans (ha i),
        show ((scheme C).germToFunctionField W).hom
        ((scheme C).presheaf.map (homOfLE hj).op (a j)) = _ from
          (germ_restrict hj (a j)).trans (ha j), eg, mul_assoc]
    · have he : W = ⊥ := by
        ext x
        exact ⟨fun hx => (hW ⟨⟨x, hx⟩⟩).elim, fun hx => hx.elim⟩
      haveI : Subsingleton Γ(scheme C, W) :=
        he.symm ▸ inferInstanceAs (Subsingleton Γ(scheme C, ⊥))
      exact Subsingleton.elim _ _)
  refine ⟨t, fun i => (JointGeometry.PlaneCurve.chartFrame_bijective C M m i).injective ?_⟩
  rw [globalCoefficient_frame]
  exact ht i

open Classical in
private theorem sectionOrder_eq (C : Data ℚ) [IsIntegral (scheme C)] (hC : IsSmooth C)
    (M : Comparison) (m : ℤ) (P : ClosedPoint C) (i : Fin 3)
    (hi : P.val ∈ modelOpen C M i) [Nonempty (modelOpen C M i)]
    (s : Γ(twist C M m, ⊤)) :
    sectionOrder C hC M m P i hi s =
      if genericCoefficient C M m i s = 0 then ⊤
      else (functionOrder C hC P (genericCoefficient C M m i s) : WithTop ℤ) := by
  classical
  rfl

private theorem order_mul (C : Data ℚ) [IsIntegral (scheme C)] (hC : IsSmooth C)
    (P : ClosedPoint C) {a b : functionField C} (ha : a ≠ 0) (hb : b ≠ 0) :
    functionOrder C hC P (a * b) = functionOrder C hC P a + functionOrder C hC P b := by
  let : Smooth (structureMap C) := hC
  let := LocallyOfFiniteType.isLocallyNoetherian (structureMap C)
  exact Scheme.ord_mul ha hb

private theorem exists_multiple (C : Data ℚ) [IsIntegral (scheme C)] (hC : IsSmooth C)
    (hI : IsGeometricallyIntegral C) (M : Comparison) (m : ℤ) (D H : Divisor C)
    (s : Γ(twist C M m, ⊤)) (hs : HasZeroDivisor C hC M m s H)
    (hdom : ∀ P, max 0 (D P) ≤ H P)
    (hn : ∀ i [Nonempty (modelOpen C M i)], genericCoefficient C M m i s ≠ 0)
    (f : functionField C) (hf : f ∈ riemannRoch C hC D) :
    ∃ t : Γ(twist C M m, ⊤), ∀ i [Nonempty (modelOpen C M i)],
      genericCoefficient C M m i t = f * genericCoefficient C M m i s := by
  classical
  let : Smooth (structureMap C) := hC
  let : JacobsonSpace (scheme C) := LocallyOfFiniteType.jacobsonSpace (structureMap C)
  have h (i : Fin 3) : ∃ a : Γ(scheme C, modelOpen C M i),
      ∀ [Nonempty (modelOpen C M i)], (scheme C).germToFunctionField _ a =
        f * genericCoefficient C M m i s := by
    by_cases hi : Nonempty (modelOpen C M i)
    · letI := hi
      have hex := exists_section_of_closed_stalks (modelOpen C M i)
        (f * genericCoefficient C M m i s) (by
          intro x hx hc
          let P : ClosedPoint C := ⟨x, hc⟩
          rcases hf with rfl | hf
          · exact ⟨0, by simp⟩
          by_cases hz : f = 0
          · exact ⟨0, by simp [hz]⟩
          obtain ⟨_, hDVR⟩ := JointGeometry.PlaneCurveCharts.closedPointDVR C hC hI P
          letI : IsDiscreteValuationRing (localRing C P) := hDVR
          apply (order_nonneg_iff_regular C hC P _ (mul_ne_zero hz (hn i))).mp
          have hh := hs P i hx
          rw [sectionOrder_eq, ite_eq_right (hn i), WithTop.coe_inj] at hh
          rw [order_mul C hC P hz (hn i), hh]
          have hP := hf P
          have hle := (le_max_right 0 (D P)).trans (hdom P)
          omega)
      obtain ⟨a, ha⟩ := hex
      exact ⟨a, by intro; exact ha⟩
    · exact ⟨0, by intro inst; exact (hi inst).elim⟩
  choose a ha using h
  obtain ⟨t, ht⟩ := glue_multiple C M m s f a ha
  exact ⟨t, fun i _ => (congrArg (fun c : Γ(scheme C, modelOpen C M i) =>
    (scheme C).germToFunctionField _ c) (ht i)).trans (ha i)⟩

private theorem genericCoefficient_add (C : Data ℚ) [IsIntegral (scheme C)] (M : Comparison)
    (m : ℤ) (i : Fin 3) [Nonempty (modelOpen C M i)] (s t : Γ(twist C M m, ⊤)) :
    genericCoefficient C M m i (s + t) =
      genericCoefficient C M m i s + genericCoefficient C M m i t := by
  have he : globalCoefficient C M m i (s + t) =
      globalCoefficient C M m i s + globalCoefficient C M m i t := by
    apply (JointGeometry.PlaneCurve.chartFrame_bijective C M m i).injective
    change _ • chartFrame C M m i = _ • chartFrame C M m i
    rw [add_smul, globalCoefficient_frame, globalCoefficient_frame,
      globalCoefficient_frame, restrictModule_add]
  unfold genericCoefficient
  rw [he, ((scheme C).germToFunctionField _).hom.map_add]

private theorem genericCoefficient_smul (C : Data ℚ) [IsIntegral (scheme C)] (M : Comparison)
    (m : ℤ) (i : Fin 3) [Nonempty (modelOpen C M i)] (a : ℚ) (s : Γ(twist C M m, ⊤)) :
    genericCoefficient C M m i (baseScalars C a • s) =
      fieldScalars C a * genericCoefficient C M m i s := by
  have he : globalCoefficient C M m i (baseScalars C a • s) =
      restrictRing le_top (baseScalars C a) * globalCoefficient C M m i s := by
    apply (JointGeometry.PlaneCurve.chartFrame_bijective C M m i).injective
    change _ • chartFrame C M m i = _ • chartFrame C M m i
    rw [mul_smul, globalCoefficient_frame, globalCoefficient_frame, restrictModule_smul]
  letI : Nonempty (⊤ : (scheme C).Opens) := ⟨⟨genericPoint (scheme C), trivial⟩⟩
  unfold genericCoefficient
  rw [he, ((scheme C).germToFunctionField _).hom.map_mul]
  exact congrArg (· * (scheme C).germToFunctionField _ (globalCoefficient C M m i s))
    (germ_restrict (le_top : modelOpen C M i ≤ ⊤) (baseScalars C a))

private theorem riemannRochSubmodule_exists (C : Data ℚ) [IsIntegral (scheme C)]
    (hC : IsSmooth C) (hI : IsGeometricallyIntegral C) (D : Divisor C) :
    letI : Module ℚ (functionField C) := Module.compHom _ (fieldScalars C)
    ∃ L : Submodule ℚ (functionField C), (L : Set (functionField C)) = riemannRoch C hC D := by
  letI : Module ℚ (functionField C) := Module.compHom _ (fieldScalars C)
  let : Smooth (structureMap C) := hC
  let := LocallyOfFiniteType.isLocallyNoetherian (structureMap C)
  letI : Nonempty (⊤ : (scheme C).Opens) := ⟨⟨genericPoint (scheme C), trivial⟩⟩
  refine ⟨{ carrier := riemannRoch C hC D
            zero_mem' := Or.inl rfl
            add_mem' := ?_
            smul_mem' := ?_ }, rfl⟩
  · intro a b ha hb
    rcases ha with rfl | ha
    · simpa using hb
    rcases hb with rfl | hb
    · simpa only [add_zero] using (show a ∈ riemannRoch C hC D from Or.inr ha)
    by_cases hab : a + b = 0
    · exact Or.inl hab
    refine Or.inr fun P => ?_
    obtain ⟨_, hdvr⟩ := JointGeometry.PlaneCurveCharts.closedPointDVR C hC hI P
    letI : IsDiscreteValuationRing (localRing C P) := hdvr
    have h : min (functionOrder C hC P a) (functionOrder C hC P b) ≤
        functionOrder C hC P (a + b) := Scheme.ord_add hab
    have h' := le_min (show -D P ≤ functionOrder C hC P a by linarith [ha P])
      (show -D P ≤ functionOrder C hC P b by linarith [hb P])
    linarith [h'.trans h]
  · intro q a ha
    change fieldScalars C q * a ∈ riemannRoch C hC D
    by_cases hq : q = 0
    · exact Or.inl (by simp [hq])
    by_cases hz : a = 0
    · exact Or.inl (by simp [hz])
    refine Or.inr fun P => ?_
    have hunit : IsUnit (baseScalars C q) := (isUnit_iff_ne_zero.mpr hq).map _
    have hscalar : functionOrder C hC P (fieldScalars C q) = 0 :=
      Scheme.ord_of_isUnit hunit (show P.val ∈ (⊤ : (scheme C).Opens) from trivial)
    rw [order_mul C hC P ((map_ne_zero (fieldScalars C)).mpr hq) hz, hscalar, zero_add]
    exact (ha.resolve_left hz) P

/-- Multiplication by the section is the inverse of the linear map taking a
ratio in a generic frame, restricted to the sections satisfying the order bounds. -/
theorem clearing_equivalence : ClearingEquivalence := by
  intro C hC hI D M m s H
  letI : GeometricallyIntegral (structureMap C) := hI
  letI : IsIntegral (scheme C) := GeometricallyIntegral.isIntegral_of_subsingleton (structureMap C)
  letI : Module ℚ (functionField C) := Module.compHom _ (fieldScalars C)
  letI : Module ℚ Γ(twist C M m, ⊤) := Module.compHom _ (baseScalars C)
  intro hs hdom hn
  classical
  obtain ⟨L, hL⟩ := riemannRochSubmodule_exists C hC hI D
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp ((chart_cover C M).symm ▸
    (show genericPoint (scheme C) ∈ (⊤ : (scheme C).Opens) from trivial))
  letI : Nonempty (modelOpen C M i) := ⟨⟨genericPoint (scheme C), hi⟩⟩
  let q : Γ(twist C M m, ⊤) →ₗ[ℚ] functionField C :=
    { toFun := fun t => genericCoefficient C M m i t / genericCoefficient C M m i s
      map_add' := fun t u => by rw [genericCoefficient_add, add_div]
      map_smul' := fun a t => by
        change genericCoefficient C M m i (baseScalars C a • t) / genericCoefficient C M m i s =
          fieldScalars C a * (genericCoefficient C M m i t / genericCoefficient C M m i s)
        rw [genericCoefficient_smul, mul_div_assoc] }
  have hq (t : Γ(twist C M m, ⊤)) (j : Fin 3) [Nonempty (modelOpen C M j)] :
      q t = genericCoefficient C M m j t / genericCoefficient C M m j s :=
    ratio_chart_independent C M m i j s t (hn i) (hn j)
  have hchar (t : Γ(twist C M m, ⊤)) :
      q t ∈ L ↔ ∀ (P : ClosedPoint C) (j : Fin 3) (hj : P.val ∈ modelOpen C M j),
        (↑(H P - D P) : WithTop ℤ) ≤ sectionOrder C hC M m P j hj t := by
    have hc (ht : q t ≠ 0) (P : ClosedPoint C) (j : Fin 3) (hj : P.val ∈ modelOpen C M j) :
        0 ≤ functionOrder C hC P (q t) + D P ↔
          (↑(H P - D P) : WithTop ℤ) ≤ sectionOrder C hC M m P j hj t := by
      letI : Nonempty (modelOpen C M j) := ⟨⟨P.val, hj⟩⟩
      have eq : genericCoefficient C M m j t = q t * genericCoefficient C M m j s :=
        (eq_div_iff (hn j)).mp (hq t j) |>.symm
      have hh := hs P j hj
      rw [sectionOrder_eq, ite_eq_right (hn j), WithTop.coe_inj] at hh
      rw [sectionOrder_eq, ite_eq_right (eq ▸ mul_ne_zero ht (hn j)), eq,
        order_mul C hC P ht (hn j), hh, WithTop.coe_le_coe]
      omega
    have hmem : q t ∈ L ↔ q t = 0 ∨ ∀ P : ClosedPoint C,
        0 ≤ functionOrder C hC P (q t) + D P :=
      Set.ext_iff.mp hL (q t)
    rw [hmem]
    by_cases hz : q t = 0
    · refine iff_of_true (Or.inl hz) (fun P j hj => ?_)
      letI : Nonempty (modelOpen C M j) := ⟨⟨P.val, hj⟩⟩
      have ht : genericCoefficient C M m j t = 0 :=
        (div_eq_zero_iff.mp ((hq t j).symm.trans hz)).resolve_right (hn j)
      rw [sectionOrder_eq, ite_eq_left ht]
      exact le_top
    · simp only [hz, false_or]
      refine ⟨fun h P j hj => (hc hz P j hj).mp (h P), fun h P => ?_⟩
      obtain ⟨j, hj⟩ := Opens.mem_iSup.mp ((chart_cover C M).symm ▸
        (show P.val ∈ (⊤ : (scheme C).Opens) from trivial))
      exact (hc hz P j hj).mpr (h P j hj)
  let V := L.comap q
  let r : V →ₗ[ℚ] L := (q.comp V.subtype).codRestrict L (fun t => t.property)
  have hr_inj : Function.Injective r := by
    intro t u e
    apply Subtype.ext
    let F : TopCat.Sheaf Ab (scheme C : TopCat) := ⟨(twist C M m).presheaf, (twist C M m).isSheaf⟩
    apply F.eq_of_locally_eq' (modelOpen C M) ⊤ (fun _ => homOfLE le_top) (chart_cover C M).ge
    intro j
    change restrictModule le_top t.val = restrictModule le_top u.val
    rw [← globalCoefficient_frame C M m j t.val, ← globalCoefficient_frame C M m j u.val]
    apply congrArg (· • chartFrame C M m j)
    by_cases hj : Nonempty (modelOpen C M j)
    · letI := hj
      apply (scheme C).germToFunctionField_injective (modelOpen C M j)
      have eq : q t.val = q u.val := congrArg Subtype.val e
      rw [hq t.val j, hq u.val j] at eq
      exact (div_left_inj' (hn j)).mp eq
    · have he : modelOpen C M j = ⊥ := by
        ext x
        exact ⟨fun hx => (hj ⟨⟨x, hx⟩⟩).elim, fun hx => hx.elim⟩
      haveI : Subsingleton Γ(scheme C, modelOpen C M j) :=
        he.symm ▸ inferInstanceAs (Subsingleton Γ(scheme C, ⊥))
      exact Subsingleton.elim _ _
  have hr_surj : Function.Surjective r := by
    intro f
    have hf : f.val ∈ riemannRoch C hC D := hL ▸ f.property
    obtain ⟨t, ht⟩ := exists_multiple C hC hI M m D H s hs hdom hn f.val hf
    have hqt : q t = f.val := (hq t i).trans ((div_eq_iff (hn i)).mpr (ht i))
    exact ⟨⟨t, show q t ∈ L from hqt.symm ▸ f.property⟩, Subtype.ext hqt⟩
  let e := LinearEquiv.ofBijective r ⟨hr_inj, hr_surj⟩
  refine ⟨L, V, e.symm, hL, Set.ext hchar, ?_, ?_⟩
  · intro f j _
    have he : q (e.symm f).val = f.val := congrArg Subtype.val (e.apply_symm_apply f)
    exact ((div_eq_iff (hn j)).mp ((hq (e.symm f).val j).symm.trans he))
  · intro t j _
    exact hq t.val j

private theorem positive_point_representation (C : Data ℚ) (entries : RationalDivisorInput C)
    (D : Divisor C) (hD : RepresentsDivisor C entries D) (P : ClosedPoint C) (hp : 0 < D P) :
    ∃ v : RationalTriple C, RepresentsPoint C v P := by
  classical
  by_contra! h
  have hzero (l : RationalDivisorInput C) :
      (l.map fun (v, n) => if RepresentsPoint C v P then n else 0).sum = 0 := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      obtain ⟨v, n⟩ := x
      simp [h v, ih]
  exact hp.ne' ((hD P).trans (hzero entries))

private theorem line_through_triple (C : Data ℚ) (v : RationalTriple C) :
    ∃ a : Fin 3 → ℚ, a ≠ 0 ∧ MvPolynomial.eval v.coordinates (lineForm a) = 0 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, v.coordinates i ≠ 0 := by
    by_contra! h
    exact v.nonzero (funext h)
  obtain ⟨j, hj⟩ := exists_ne i
  let a : Fin 3 → ℚ :=
    fun k => (if k = i then v.coordinates j else 0) -
      (if k = j then v.coordinates i else 0)
  refine ⟨a, ?_, ?_⟩
  · intro h
    have h' := congrFun h j
    simp [a, hj, hi] at h'
  · simp only [lineForm, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, a,
      sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    ring

private theorem lineForm_homogeneous (a : Fin 3 → ℚ) :
    (lineForm a).IsHomogeneous 1 := by
  apply MvPolynomial.IsHomogeneous.sum
  intro i _
  exact (MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X _ _)

private theorem exists_line_product (C : Data ℚ) (entries : RationalDivisorInput C)
    (D : Divisor C) (hD : RepresentsDivisor C entries D) :
    ∃ (a : ClosedPoint C → Fin 3 → ℚ) (m : ℕ) (h : MvPolynomial (Fin 3) ℚ),
      (∀ P ∈ positiveSupport C D, a P ≠ 0 ∧
        ∃ v : RationalTriple C, RepresentsPoint C v P ∧
          MvPolynomial.eval v.coordinates (lineForm (a P)) = 0) ∧
      m = ∑ P ∈ positiveSupport C D, (D P).toNat ∧
      h = ∏ P ∈ positiveSupport C D, lineForm (a P) ^ (D P).toNat ∧
      (h = 1 ∧ m = 0 ∨ (positiveSupport C D).Nonempty) ∧ h.IsHomogeneous m := by
  classical
  have hl (P : ClosedPoint C) : ∃ a : Fin 3 → ℚ, P ∈ positiveSupport C D →
      a ≠ 0 ∧ ∃ v : RationalTriple C, RepresentsPoint C v P ∧
        MvPolynomial.eval v.coordinates (lineForm a) = 0 := by
    by_cases hp : P ∈ positiveSupport C D
    · obtain ⟨v, hv⟩ := positive_point_representation C entries D hD P
        ((Finset.mem_filter.mp hp).2)
      obtain ⟨a, ha, hav⟩ := line_through_triple C v
      exact ⟨a, fun _ => ⟨ha, v, hv, hav⟩⟩
    · exact ⟨0, fun hp' => (hp hp').elim⟩
  choose a ha using hl
  refine ⟨a, _, _, ha, rfl, rfl, ?_, ?_⟩
  · by_cases h : (positiveSupport C D).Nonempty
    · exact Or.inr h
    · have he := Finset.not_nonempty_iff_eq_empty.mp h
      simp [he]
  · apply MvPolynomial.IsHomogeneous.prod
    intro P _
    simpa using (lineForm_homogeneous (a P)).pow (D P).toNat

section HomogeneousForms

open Specs.SchemeFoundations.ProjectiveTwistSheaves (P chart modelTwist)
open Specs.SchemeFoundations.PlaneHypersurfaceTwistSequence (Equation chartEquation fixedChart)
open Specs.SchemeFoundations.ProjectiveDehomogenization (dehomogenize Localized dehomogenizedIdeal)
open Specs.JointGeometry.PlaneCurveCharts (chartPolynomials equation)
open SchemeFoundations.LineBundles (pullbackSection)
open private modelEquation modelEquation_overlap from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PlaneHypersurfaceTwistSequence
open private twistFrame initialFrame Frame.sec Frame.power_sec Frame.dualMap Frame.dualSection
  Frame.dual_value homOn_determined
  twistFrame_change transitionUnit from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveTwistSheaves
open private pullRingEquiv pinnedComparison_chart from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AmbientProjectiveCanonicalForms
open private polynomialKernel from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_04_Charts

private theorem twistFrame_eq_ambientFrame (M : Comparison) (m : ℤ) (i : Fin 3) :
    Frame.sec (twistFrame M.D m i) = ambientFrame M m i := by
  let a := initialFrame M.D i
  have h : Frame.dualMap a = M.T.dualMap i := homOn_determined a _ _
    ((Frame.dual_value a).trans (M.T.dualMap_value i).symm)
  refine (Frame.power_sec a m).trans ?_
  unfold Frame.dualSection
  rw [h]
  rfl

private theorem ambientForm_exists (M : Comparison) {m : ℕ} (F : Equation ℚ m) :
    ∃ t : Γ(modelTwist M.p m, ⊤), ∀ i,
      restrictModule (V := chart M.G {i}) le_top t =
        modelEquation M F i • ambientFrame M m i := by
  let V : Fin 3 → (P M.p).Opens := fun i => chart M.G {i}
  let N := modelTwist M.p m
  let Q : TopCat.Sheaf Ab (P M.p : TopCat) := ⟨N.presheaf, N.isSheaf⟩
  refine (Q.existsUnique_gluing' V ⊤ (fun _ => homOfLE le_top) M.C.cover.ge
    (fun i => modelEquation M F i • ambientFrame M m i) ?_).exists
  intro i j
  let hᵢ : V i ⊓ V j ≤ V i := inf_le_left
  let hⱼ : V i ⊓ V j ≤ V j := inf_le_right
  let u := transitionUnit i j hᵢ hⱼ
  change restrictModule hᵢ (modelEquation M F i • ambientFrame M m i) =
    restrictModule hⱼ (modelEquation M F j • ambientFrame M m j)
  rw [restrictModule_smul, restrictModule_smul, ← twistFrame_eq_ambientFrame,
    ← twistFrame_eq_ambientFrame, twistFrame_change M.D (m : ℤ) i j hᵢ hⱼ,
    modelEquation_overlap M F i j hᵢ hⱼ, smul_smul]
  change _ = ((↑(u ^ (-(m : ℤ))) * restrictRing hᵢ (modelEquation M F i)) *
    ↑(u ^ (m : ℤ))) • _
  rw [mul_comm (↑(u ^ (-(m : ℤ))) : Γ(P M.p, V i ⊓ V j)), mul_assoc,
    ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, mul_one]

private theorem modelEquation_pullback (C : Data ℚ) (M : Comparison) {m : ℕ}
    (F : Equation ℚ m) (i : Fin 3) :
    (modelInclusion C M).app (chart M.G {i}) (modelEquation M F i) =
      (scheme C).presheaf.map (eqToHom (modelOpen_eq C M i)).op
        (chartPolynomials C i (dehomogenize ℚ i F.val)) := by
  let U := chart M.G {i}
  let A := fixedChart ℚ i
  let E := pinnedComparison_chart ℚ M i
  have e : M.C.compare.hom.appLE U A E.ge (modelEquation M F i) = chartEquation F i :=
    (pullRingEquiv M E).apply_symm_apply (chartEquation F i)
  have comp := Scheme.Hom.appLE_comp_appLE (inclusion C) M.C.compare.hom
    U A (modelOpen C M i) E.ge (modelOpen_eq C M i).le
  have app :
      (modelInclusion C M).appLE U (modelOpen C M i) le_rfl =
        (modelInclusion C M).app U := Scheme.Hom.appLE_eq_app ..
  change _ = (modelInclusion C M).appLE U (modelOpen C M i) le_rfl at comp
  rw [app] at comp
  have he := ConcreteCategory.congr_hom comp (modelEquation M F i)
  change (inclusion C).appLE A (modelOpen C M i) (modelOpen_eq C M i).le
    (M.C.compare.hom.appLE U A E.ge (modelEquation M F i)) = _ at he
  rw [e] at he
  exact he.symm

private theorem form_section_exists (C : Data ℚ) (M : Comparison) {m : ℕ}
    (h : MvPolynomial (Fin 3) ℚ) (hh : h.IsHomogeneous m) :
    ∃ s : Γ(twist C M m, ⊤), RepresentsForm C M m h s := by
  let F : Equation ℚ m := ⟨h, hh⟩
  obtain ⟨t, ht⟩ := ambientForm_exists M F
  let p := modelInclusion C M
  let N := modelTwist M.p m
  let η := ((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app N)
  let e : (⊤ : (scheme C).Opens) ≤ p ⁻¹ᵁ ⊤ := by simp
  let v : Γ(twist C M m, p ⁻¹ᵁ ⊤) := η.app ⊤ t
  let s : Γ(twist C M m, ⊤) := restrictModule e v
  refine ⟨s, fun i => ?_⟩
  apply (JointGeometry.PlaneCurve.chartFrame_bijective C M m i).injective
  change _ • chartFrame C M m i = globalCoefficient C M m i s • chartFrame C M m i
  rw [globalCoefficient_frame, ← modelEquation_pullback C M F i]
  let U := chart M.G {i}
  have he := (PresheafOfModules.naturality_apply η.val (homOfLE (le_top : U ≤ ⊤)).op t).symm
  change restrictModule (p.preimage_mono (show U ≤ ⊤ from le_top)) (η.app ⊤ t) =
    η.app U (restrictModule le_top t) at he
  rw [ht i, Scheme.Modules.Hom.app_smul] at he
  exact he.symm.trans (by
    change restrictModule _ v = restrictModule le_top (restrictModule e v)
    rw [restrictModule_comp])

-- Vanishing on the coordinate charts gives divisibility after inverting each
-- coordinate. Two relatively prime coordinate powers remove the denominators.
private theorem homogeneous_dvd_of_chart_zero (C : Data ℚ) {m : ℕ}
    (h : MvPolynomial (Fin 3) ℚ) (hh : h.IsHomogeneous m)
    (hz : ∀ i, chartPolynomials C i (dehomogenize ℚ i h) = 0) :
    C.equation.val ∣ h := by
  let R := MvPolynomial (Fin 3) ℚ
  let F : R := C.equation.val
  have hp (i : Fin 3) : ∃ n : ℕ, F ∣ MvPolynomial.X i ^ n * h := by
    let I : Ideal R := (ideal C).toIdeal
    let L := Localized ℚ i
    let f := (SchemeFoundations.ProjectiveDehomogenization.laurentEquiv ℚ i).toRingEquiv
    have hq := RingHom.mem_ker.mpr (hz i)
    rw [polynomialKernel] at hq
    have he : dehomogenize ℚ i h ∈ dehomogenizedIdeal ℚ i I := by
      rwa [SchemeFoundations.PlaneHypersurfaceTwistSequence.dehomogenizedPlaneIdeal_eq_span
        C.equation (ideal C) rfl i]
    have hm : f (algebraMap R L h) ∈ (I.map (algebraMap R L)).map f.toRingHom := by
      change SchemeFoundations.ProjectiveDehomogenization.toLaurent ℚ i (algebraMap R L h) ∈
        (I.map (algebraMap R L)).map
          (Specs.SchemeFoundations.ProjectiveDehomogenization.toLaurent ℚ i).toRingHom
      rw [SchemeFoundations.ProjectiveDehomogenization.localizedIdeal ℚ i I (ideal C).isHomogeneous,
        SchemeFoundations.ProjectiveDehomogenization.toLaurentHomogeneous ℚ i h m hh]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem LaurentPolynomial.C he)
    have hm' : algebraMap R L h ∈ I.map (algebraMap R L) := by
      have heq : ((I.map (algebraMap R L)).map f.toRingHom).comap f.toRingHom =
          I.map (algebraMap R L) := Ideal.comap_map_of_bijective f.toRingHom f.bijective
      exact heq ▸ (show algebraMap R L h ∈ Ideal.comap f.toRingHom
        ((I.map (algebraMap R L)).map f.toRingHom) from hm)
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ :=
      (IsLocalization.algebraMap_mem_map_algebraMap_iff
        (Submonoid.powers (MvPolynomial.X i : R)) L I h).mp hm'
    exact ⟨n, Ideal.mem_span_singleton.mp hn⟩
  obtain ⟨n, hn⟩ := hp 0
  obtain ⟨l, hl⟩ := hp 1
  letI := UniqueFactorizationMonoid.toGCDMonoid R
  let x : R := MvPolynomial.X (0 : Fin 3)
  let y : R := MvPolynomial.X (1 : Fin 3)
  have hxy : IsRelPrime x y := by
    refine (MvPolynomial.X_prime (i := (0 : Fin 3)) (R := ℚ)).irreducible.isRelPrime_iff_not_dvd.mpr ?_
    exact fun h => (by decide : (0 : Fin 3) ≠ 1) (MvPolynomial.X_dvd_X.mp h)
  have hg : IsUnit (gcd (x ^ n) (y ^ l)) :=
    gcd_isUnit_iff_isRelPrime.mpr hxy.pow
  have hd := dvd_gcd hn hl
  exact hd.trans ((gcd_mul_right' h (x ^ n) (y ^ l)).dvd.trans
    (show gcd (x ^ n) (y ^ l) * h ∣ h from hg.mul_left_dvd.mpr dvd_rfl))

private def formCoefficient (C : Data ℚ) (M : Comparison) (i : Fin 3) :
    MvPolynomial (Fin 3) ℚ →+* Γ(scheme C, modelOpen C M i) :=
  ((scheme C).presheaf.map (eqToHom (modelOpen_eq C M i)).op).hom.comp
    ((chartPolynomials C i).comp (dehomogenize ℚ i).toRingHom)

private theorem lineForm_ne_zero {a : Fin 3 → ℚ} (ha : a ≠ 0) : lineForm a ≠ 0 := by
  classical
  intro he
  apply ha
  funext i
  have hc := congrArg ((fun q : MvPolynomial (Fin 3) ℚ => q.coeff (Finsupp.single i 1))) he
  simpa [lineForm, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
    Finsupp.single_eq_single_iff, Finset.sum_ite_eq'] using hc

private theorem chart_line_ne_zero (C : Data ℚ) [IsIntegral (scheme C)]
    (hd : 2 ≤ C.degree) (M : Comparison) (i : Fin 3) [Nonempty (modelOpen C M i)]
    {a : Fin 3 → ℚ} (ha : a ≠ 0) :
    (scheme C).germToFunctionField (modelOpen C M i) (formCoefficient C M i (lineForm a)) ≠ 0 := by
  classical
  intro hzero
  obtain ⟨s, hs⟩ := form_section_exists C M (lineForm a) (lineForm_homogeneous a)
  have hzi : genericCoefficient C M (1 : ℕ) i s = 0 := by
    change (scheme C).germToFunctionField _ (globalCoefficient C M (1 : ℕ) i s) = 0
    exact (congrArg (fun z : Γ(scheme C, modelOpen C M i) =>
      (scheme C).germToFunctionField _ z) (hs i).symm).trans hzero
  have hz (j : Fin 3) : formCoefficient C M j (lineForm a) = 0 := by
    by_cases hj : Nonempty (modelOpen C M j)
    · letI := hj
      obtain ⟨r, hr⟩ := coefficient_transition C M (1 : ℕ) j i
      apply (scheme C).germToFunctionField_injective (modelOpen C M j)
      have h := hr s
      rw [hzi, zero_mul] at h
      exact (congrArg (fun z : Γ(scheme C, modelOpen C M j) =>
        (scheme C).germToFunctionField _ z) (hs j)).trans
          (h.trans (((scheme C).germToFunctionField _).hom.map_zero.symm))
    · have he : modelOpen C M j = ⊥ := by
        ext x
        exact ⟨fun hx => (hj ⟨⟨x, hx⟩⟩).elim, fun hx => hx.elim⟩
      haveI : Subsingleton Γ(scheme C, modelOpen C M j) :=
        he.symm ▸ inferInstanceAs (Subsingleton Γ(scheme C, ⊥))
      exact Subsingleton.elim _ _
  have hdvd := homogeneous_dvd_of_chart_zero C (lineForm a) (lineForm_homogeneous a) (fun j => by
    let f := (scheme C).presheaf.map (eqToHom (modelOpen_eq C M j)).op
    have hi : IsIso f := inferInstance
    apply (ConcreteCategory.injective_of_mono_of_preservesPullback f)
    exact (hz j).trans f.hom.map_zero.symm)
  have hdeg := MvPolynomial.totalDegree_le_of_dvd_of_isDomain hdvd (lineForm_ne_zero ha)
  rw [(lineForm_homogeneous a).totalDegree (lineForm_ne_zero ha),
    C.equation.property.totalDegree C.nonzero] at hdeg
  omega

open private basicOpen_ratio from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteTwistPresentations

private theorem line_germ_nonunit (C : Data ℚ) (M : Comparison)
    (P : ClosedPoint C) (i : Fin 3) (hi : P.val ∈ modelOpen C M i)
    (a : Fin 3 → ℚ) (h : lineForm a ∈ (inclusion C P.val).asHomogeneousIdeal) :
    ¬ IsUnit ((scheme C).presheaf.germ _ P.val hi (formCoefficient C M i (lineForm a))) := by
  open Specs.SchemeFoundations.RelativeProjectiveSpace (grading) in
  let g := grading ℚ 2
  let F : Equation ℚ 1 := ⟨lineForm a, lineForm_homogeneous a⟩
  let r := chartEquation F i
  have hr : (Proj g).basicOpen r = fixedChart ℚ i ⊓ Proj.basicOpen g (lineForm a) := by
    unfold r chartEquation
    rw [SchemeFoundations.PlaneHypersurfaceTwistSequence.planeChartEquation_eq_fraction]
    exact basicOpen_ratio g (MvPolynomial.isHomogeneous_X ℚ i) F.property
  rw [← Scheme.mem_basicOpen]
  change P.val ∉ (scheme C).basicOpen
    ((inclusion C).appLE (fixedChart ℚ i) (modelOpen C M i) (modelOpen_eq C M i).le r)
  have e : modelOpen C M i ≤ inclusion C ⁻¹ᵁ fixedChart ℚ i := (modelOpen_eq C M i).le
  rw [Scheme.basicOpen_appLE (inclusion C) (modelOpen C M i) (fixedChart ℚ i) e r, hr]
  exact fun hx => (Proj.mem_basicOpen g (lineForm a) _).mp hx.2.2 h

private theorem order_of_chartSection (C : Data ℚ) [IsIntegral (scheme C)]
    (hC : IsSmooth C) (P : ClosedPoint C) [IsDiscreteValuationRing (localRing C P)]
    {U : (scheme C).Opens} [Nonempty U] (hP : P.val ∈ U) (a : Γ(scheme C, U))
    (ha : (scheme C).germToFunctionField U a ≠ 0) :
    0 ≤ functionOrder C hC P ((scheme C).germToFunctionField U a) ∧
    (functionOrder C hC P ((scheme C).germToFunctionField U a) = 0 ↔
      IsUnit ((scheme C).presheaf.germ U P.val hP a)) := by
  let R := localRing C P
  let K := functionField C
  let v := IsDiscreteValuationRing.maximalIdeal R
  let g := (scheme C).presheaf.germ U P.val hP a
  have hg : algebraMap R K g = (scheme C).germToFunctionField U a :=
    (scheme C).algebraMap_germ_eq_germToFunctionField hP a
  refine ⟨(order_nonneg_iff_regular C hC P _ ha).mpr ⟨g, hg⟩, ?_⟩
  let : Smooth (structureMap C) := hC
  let := LocallyOfFiniteType.isLocallyNoetherian (structureMap C)
  have hc := order_coheight C P
  have dim : Ring.KrullDimLE 1 ↑R := krullDimLE_of_coheight_le hc.le
  change Scheme.ord ((scheme C).germToFunctionField U a) P.val = 0 ↔ IsUnit g
  rw [Scheme.ord_eq_iff hc ha]
  change Ring.ordFrac R ((scheme C).germToFunctionField U a) = 1 ↔ IsUnit g
  rw [Ring.ordFrac_eq_valuation_inv, inv_eq_one, ← hg,
    IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem]
  exact IsLocalRing.notMem_maximalIdeal

private theorem zeroDivisor_exists (C : Data ℚ) [IsIntegral (scheme C)] (hC : IsSmooth C)
    (hI : IsGeometricallyIntegral C) (M : Comparison) (m : ℤ) (s : Γ(twist C M m, ⊤))
    (hn : ∀ i [Nonempty (modelOpen C M i)], genericCoefficient C M m i s ≠ 0) :
    ∃ H : Divisor C, HasZeroDivisor C hC M m s H := by
  classical
  let X := scheme C
  let : Smooth (structureMap C) := hC
  let : IsProper (structureMap C) := JointGeometry.PlaneCurveCharts.proper C
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (structureMap C)
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (structureMap C)
  let : IsNoetherian X := ⟨⟩
  have hs (P : ClosedPoint C) : ∃ i, P.val ∈ modelOpen C M i :=
    Opens.mem_iSup.mp ((chart_cover C M).symm ▸ (show P.val ∈ (⊤ : X.Opens) from trivial))
  choose i hi using hs
  let A (P : ClosedPoint C) :=
    letI : Nonempty (modelOpen C M (i P)) := ⟨⟨P.val, hi P⟩⟩
    functionOrder C hC P (genericCoefficient C M m (i P) s)
  have hann (P : ClosedPoint C) (j : Fin 3) (hj : P.val ∈ modelOpen C M j) :
      sectionOrder C hC M m P j hj s = (A P : WithTop ℤ) := by
    let W := modelOpen C M (i P) ⊓ modelOpen C M j
    letI : Nonempty (modelOpen C M (i P)) := ⟨⟨P.val, hi P⟩⟩
    letI : Nonempty (modelOpen C M j) := ⟨⟨P.val, hj⟩⟩
    letI : Nonempty W := ⟨⟨P.val, hi P, hj⟩⟩
    obtain ⟨r, hr, h⟩ := coefficient_transition_on C M m (i P) j
      (W := W) inf_le_left inf_le_right
    have hu : functionOrder C hC P (X.germToFunctionField W r) = 0 :=
      Scheme.ord_of_isUnit hr (show P.val ∈ W from ⟨hi P, hj⟩)
    have hne : X.germToFunctionField W r ≠ 0 :=
      (hr.map (X.germToFunctionField W).hom).ne_zero
    have he : A P = functionOrder C hC P (genericCoefficient C M m j s) := by
      change functionOrder C hC P (genericCoefficient C M m (i P) s) = _
      rw [h s, order_mul C hC P (hn j) hne, hu, add_zero]
    rw [sectionOrder_eq, ite_eq_right (hn j), he]
  -- Each closed set here misses a nonempty basic open, so it contains only
  -- finitely many codimension-one points of the Noetherian curve.
  let Z (j : Fin 3) : Set X := closure
    ((modelOpen C M j : Set X) \ (X.basicOpen (globalCoefficient C M m j s) : Set X))
  have hfin (j : Fin 3) : {x ∈ Z j | coheight x = 1}.Finite := by
    by_cases h : Nonempty (modelOpen C M j)
    · letI := h
      have hx : genericPoint X ∈ modelOpen C M j :=
        ((genericPoint_spec X).mem_open_set_iff (modelOpen C M j).isOpen).mpr
          (by simpa using h)
      have hg : genericPoint X ∈ X.basicOpen (globalCoefficient C M m j s) := by
        rw [Scheme.mem_basicOpen X _ _ hx]
        exact isUnit_iff_ne_zero.mpr (hn j)
      have hZ : Z j ⊆ (X.basicOpen (globalCoefficient C M m j s) : Set X)ᶜ :=
        closure_minimal (fun _ hx => hx.2) (X.basicOpen _).isOpen.isClosed_compl
      have hproper : closure (Z j) ≠ Set.univ := by
        rw [isClosed_closure.closure_eq]
        intro he
        have hm : genericPoint X ∈ Z j := by
          unfold Z
          rw [he]
          trivial
        exact hZ hm hg
      haveI : QuasiSober (Z j) := isClosed_closure.isClosedEmbedding_subtypeVal.quasiSober
      exact NoetherianSpace.finite_coheight_one_of_closure_ne_univ hproper
    · have he : (modelOpen C M j : Set X) = ∅ :=
        Set.not_nonempty_iff_eq_empty.mp (by simpa using h)
      simp [Z, he]
  have hA : (Function.support A).Finite := by
    have hf : (⋃ j : Fin 3, {x ∈ Z j | coheight x = 1}).Finite := Set.finite_iUnion hfin
    apply (hf.preimage_embedding ⟨Subtype.val, Subtype.val_injective⟩).subset
    intro P hP
    letI : Nonempty (modelOpen C M (i P)) := ⟨⟨P.val, hi P⟩⟩
    obtain ⟨_, hDVR⟩ := JointGeometry.PlaneCurveCharts.closedPointDVR C hC hI P
    letI : IsDiscreteValuationRing (localRing C P) := hDVR
    apply Set.mem_iUnion.mpr
    refine ⟨i P, subset_closure ⟨hi P, ?_⟩, order_coheight C P⟩
    intro hp
    have hu := (Scheme.mem_basicOpen X _ P.val (hi P)).mp hp
    exact hP ((order_of_chartSection C hC P (hi P) _
      (hn (i P))).2.mpr hu)
  exact ⟨Finsupp.ofSupportFinite A hA, hann⟩

private theorem order_pow (C : Data ℚ) [IsIntegral (scheme C)] (hC : IsSmooth C)
    (P : ClosedPoint C) {b : functionField C} (hb : b ≠ 0) (n : ℕ) :
    functionOrder C hC P (b ^ n) = n * functionOrder C hC P b := by
  let : Smooth (structureMap C) := hC
  let := LocallyOfFiniteType.isLocallyNoetherian (structureMap C)
  letI : Nonempty (⊤ : (scheme C).Opens) := ⟨⟨genericPoint (scheme C), trivial⟩⟩
  induction n with
  | zero =>
    have h : functionOrder C hC P 1 = 0 := by
      have hu : IsUnit (1 : Γ(scheme C, ⊤)) := isUnit_one
      have hu' := Scheme.ord_of_isUnit hu (show P.val ∈ (⊤ : (scheme C).Opens) from trivial)
      have he : (scheme C).germToFunctionField ⊤ (1 : Γ(scheme C, ⊤)) = 1 :=
        ((scheme C).germToFunctionField ⊤).hom.map_one
      rw [he] at hu'
      exact hu'
    simpa using h
  | succ n ih =>
    rw [pow_succ, order_mul C hC P (pow_ne_zero n hb) hb, ih, Nat.cast_succ, add_mul, one_mul]

private theorem order_prod (C : Data ℚ) [IsIntegral (scheme C)] (hC : IsSmooth C)
    (P : ClosedPoint C) {ι : Type} (S : Finset ι) (b : ι → functionField C)
    (hb : ∀ i ∈ S, b i ≠ 0) :
    functionOrder C hC P (∏ i ∈ S, b i) = ∑ i ∈ S, functionOrder C hC P (b i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa using order_pow C hC P (b := 1) one_ne_zero 0
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, order_mul C hC P
      (hb i (Finset.mem_insert_self _ _))
      (Finset.prod_ne_zero_iff.mpr (fun j hj => hb j (Finset.mem_insert_of_mem hj))),
      ih (fun j hj => hb j (Finset.mem_insert_of_mem hj))]

theorem denominator_exists : DenominatorExists := by
  intro C hd hC hI entries D hD M
  let : GeometricallyIntegral (structureMap C) := hI
  let : IsIntegral (scheme C) := GeometricallyIntegral.isIntegral_of_subsingleton (structureMap C)
  classical
  obtain ⟨a, m, h, ha, hm, hp, hempty, hh⟩ := exists_line_product C entries D hD
  obtain ⟨s, hs⟩ := form_section_exists C M h hh
  have hprod (i : Fin 3) [Nonempty (modelOpen C M i)] :
      genericCoefficient C M m i s = ∏ P ∈ positiveSupport C D,
        (scheme C).germToFunctionField (modelOpen C M i) (formCoefficient C M i (lineForm (a P))) ^
          (D P).toNat := by
    change ((scheme C).germToFunctionField _).hom (globalCoefficient C M m i s) = _
    rw [← hs i]
    change ((scheme C).germToFunctionField _).hom (formCoefficient C M i h) = _
    rw [hp, map_prod, map_prod]
    simp only [map_pow]
  have hn (i : Fin 3) [Nonempty (modelOpen C M i)] : genericCoefficient C M m i s ≠ 0 := by
    rw [hprod]
    exact Finset.prod_ne_zero_iff.mpr (fun P hP =>
      pow_ne_zero _ (chart_line_ne_zero C hd M i (ha P hP).1))
  obtain ⟨H, hH⟩ := zeroDivisor_exists C hC hI M m s hn
  refine ⟨a, m, h, s, H, ha, hm, hp, hempty, hh, hs, hn, hH, fun P => ?_⟩
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp ((chart_cover C M).symm ▸
    (show P.val ∈ (⊤ : (scheme C).Opens) from trivial))
  letI : Nonempty (modelOpen C M i) := ⟨⟨P.val, hi⟩⟩
  obtain ⟨_, hDVR⟩ := JointGeometry.PlaneCurveCharts.closedPointDVR C hC hI P
  letI : IsDiscreteValuationRing (localRing C P) := hDVR
  let b (Q : ClosedPoint C) :=
    (scheme C).germToFunctionField (modelOpen C M i) (formCoefficient C M i (lineForm (a Q)))
  have hb (Q) (hQ : Q ∈ positiveSupport C D) : b Q ≠ 0 :=
    chart_line_ne_zero C hd M i (ha Q hQ).1
  have hnonneg (Q) (hQ : Q ∈ positiveSupport C D) : 0 ≤ functionOrder C hC P (b Q) :=
    (order_of_chartSection C hC P hi _ (hb Q hQ)).1
  have horders := hH P i hi
  rw [sectionOrder_eq, ite_eq_right (hn i), WithTop.coe_inj, hprod,
    order_prod C hC P _ (fun Q => b Q ^ (D Q).toNat)
      (fun Q hQ => pow_ne_zero _ (hb Q hQ))] at horders
  have hsum : H P = ∑ Q ∈ positiveSupport C D, ((D Q).toNat : ℤ) * functionOrder C hC P (b Q) := by
    rw [← horders]
    exact Finset.sum_congr rfl (fun Q hQ => order_pow C hC P (hb Q hQ) _)
  by_cases hpos : 0 < D P
  · have hP : P ∈ positiveSupport C D :=
      Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hpos.ne', hpos⟩
    obtain ⟨v, hv, hv0⟩ := (ha P hP).2
    have hline := (hv 1 (lineForm (a P)) (lineForm_homogeneous _)).mpr hv0
    have hord := order_of_chartSection C hC P hi _ (hb P hP)
    have hne : functionOrder C hC P (b P) ≠ 0 :=
      fun hz => line_germ_nonunit C M P i hi (a P) hline (hord.2.mp hz)
    have hone : 1 ≤ functionOrder C hC P (b P) := by
      have := hnonneg P hP
      omega
    have hsingle := Finset.single_le_sum
      (f := fun Q => ((D Q).toNat : ℤ) * functionOrder C hC P (b Q))
      (fun Q hQ => mul_nonneg (Int.natCast_nonneg _) (hnonneg Q hQ)) hP
    rw [max_eq_right hpos.le, hsum]
    exact (by
      rw [Int.toNat_of_nonneg hpos.le]
      simpa using mul_le_mul_of_nonneg_left hone hpos.le :
        D P ≤ ((D P).toNat : ℤ) * functionOrder C hC P (b P)).trans hsingle
  · rw [max_eq_left (le_of_not_gt hpos), hsum]
    exact Finset.sum_nonneg (fun Q hQ => mul_nonneg (Int.natCast_nonneg _) (hnonneg Q hQ))

end HomogeneousForms

end JointGeometry.PlaneCurveClear

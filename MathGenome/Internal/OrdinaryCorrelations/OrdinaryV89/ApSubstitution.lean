import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApSubstitution
import Mathlib.Analysis.Calculus.Deriv.AffineMap

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Topology

namespace OrdinaryV89

theorem jacobianSubstitution : Specs.OrdinaryV89.jacobianSubstitutionStatement := by
  intro X _ _ _ _ _ μ _ E F D hE hD hF
  refine ⟨measurable_image_of_fderivWithin hE hD hF,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul μ hE hD hF, ?_⟩
  intro g
  exact ⟨integrableOn_image_iff_integrableOn_abs_det_fderiv_smul μ hE hD hF g,
    integral_image_eq_integral_abs_det_fderiv_smul μ hE hD hF g⟩

theorem openSubstitution : Specs.OrdinaryV89.openSubstitutionStatement := by
  intro X _ _ _ _ _ μ _ U E F hU hC hF hE hEU
  have hD : ∀ x ∈ E, HasFDerivWithinAt F (fderiv ℝ F x) E x := by
    intro x hx
    have h := hC.differentiableOn (by simp) x (hEU hx)
    exact (h.differentiableAt (hU.mem_nhds (hEU hx))).hasFDerivAt.hasFDerivWithinAt
  exact jacobianSubstitution μ hE hD (hF.mono hEU)

theorem monotoneSubstitution : Specs.OrdinaryV89.monotoneSubstitutionStatement := by
  intro I E F D hmono hD hE hEI
  have hF : InjOn F E := (hmono.elim StrictMonoOn.injOn StrictAntiOn.injOn).mono hEI
  have hDE : ∀ x ∈ E, HasDerivWithinAt F (D x) E x :=
    fun x hx => (hD x (hEI hx)).mono hEI
  have hL := lintegral_image_eq_lintegral_abs_deriv_mul hE hDE hF
  refine ⟨measurable_image_of_fderivWithin hE
    (fun x hx => (hDE x hx).hasFDerivWithinAt) hF, ?_, hL, ?_⟩
  · simpa only [setLIntegral_one, mul_one] using hL (fun _ => 1)
  · intro g
    exact ⟨integrableOn_image_iff_integrableOn_abs_deriv_smul hE hDE hF g,
      integral_image_eq_integral_abs_deriv_smul hE hDE hF g⟩

theorem intervalImageLength : Specs.OrdinaryV89.intervalImageLengthStatement := by
  intro a b F D hmono hD
  have hContinuous : ContinuousOn F (uIcc a b) :=
    fun x hx => (hD x hx).continuousWithinAt
  have hFinite : volume (F '' uIcc a b) ≠ ∞ :=
    (isCompact_uIcc.image_of_continuousOn hContinuous).measure_lt_top.ne
  obtain ⟨hIntegrable, hIntegral⟩ :=
    (monotoneSubstitution hmono hD measurableSet_uIcc Subset.rfl).2.2.2 (fun _ => 1)
  refine ⟨?_, ?_⟩
  · simpa only [mul_one] using hIntegrable.mp (integrableOn_const hFinite)
  · simpa only [setIntegral_const, smul_eq_mul, mul_one] using hIntegral

private theorem det_eq_coordinate_partial {d : ℕ} (i : Fin d)
    {U : Set (Fin d → ℝ)} {F : (Fin d → ℝ) → Fin d → ℝ}
    (hU : IsOpen U) (hfixed : ∀ x ∈ U, ∀ j ≠ i, F x j = x j)
    {x : Fin d → ℝ} (hx : x ∈ U) (hD : HasFDerivAt F (fderiv ℝ F x) x) :
    (fderiv ℝ F x).det = fderiv ℝ F x (Pi.single i 1) i := by
  have hrow (j : Fin d) (hj : j ≠ i) (v : Fin d → ℝ) : fderiv ℝ F x v j = v j := by
    let p : (Fin d → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
    have hEq : (p ∘ F) =ᶠ[𝓝 x] p := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact hfixed y hy j hj
    have h := (p.hasFDerivAt.comp x hD).unique (p.hasFDerivAt.congr_of_eventuallyEq hEq)
    exact congrArg (fun A : (Fin d → ℝ) →L[ℝ] ℝ => A v) h
  let M := LinearMap.toMatrix (Pi.basisFun ℝ (Fin d)) (Pi.basisFun ℝ (Fin d))
    (fderiv ℝ F x).toLinearMap
  let c : Fin d → ℝ := fun k => fderiv ℝ F x (Pi.single k 1) i
  have hmatrix : M = (1 : Matrix (Fin d) (Fin d) ℝ).updateRow i (∑ k, c k •
      (1 : Matrix (Fin d) (Fin d) ℝ) k) := by
    ext j k
    simp only [M, LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply,
      ContinuousLinearMap.coe_coe]
    by_cases hj : j = i
    · subst j
      simp [Matrix.updateRow_apply, Matrix.one_apply, Finset.sum_apply, c]
    · simp [Matrix.updateRow_apply, hj, hrow j hj, Pi.single_apply, Matrix.one_apply]
  change LinearMap.det (fderiv ℝ F x).toLinearMap = c i
  rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin d))]
  change M.det = c i
  rw [hmatrix, Matrix.det_updateRow_sum, Matrix.det_one, smul_eq_mul, mul_one]

private theorem injOn_of_coordinate_replacement {d : ℕ} (i : Fin d)
    {U : Set (Fin d → ℝ)} {F : (Fin d → ℝ) → Fin d → ℝ}
    (hU : Convex ℝ U) (hD : ∀ x ∈ U, HasFDerivAt F (fderiv ℝ F x) x)
    (hfixed : ∀ x ∈ U, ∀ j ≠ i, F x j = x j)
    (hnz : ∀ x ∈ U, fderiv ℝ F x (Pi.single i 1) i ≠ 0) :
    InjOn F U := by
  intro x hx y hy hxy
  by_contra hne
  have hother (j : Fin d) (hj : j ≠ i) : x j = y j := by
    rw [← hfixed x hx j hj, ← hfixed y hy j hj, hxy]
  have hi : y i - x i ≠ 0 := by
    intro hz
    apply hne
    funext j
    by_cases hj : j = i
    · subst j
      exact (sub_eq_zero.mp hz).symm
    · exact hother j hj
  have hdir : y - x = (y i - x i) • Pi.single i 1 := by
    funext j
    by_cases hj : j = i
    · subst j
      simp
    · simp [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_of_ne hj, hother j hj]
  let p : ℝ → Fin d → ℝ := AffineMap.lineMap x y
  let g : ℝ → ℝ := fun t => F (p t) i
  have hp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : p t ∈ U :=
    hU.segment_subset hx hy (lineMap_mem_segment ℝ x y ht)
  have hg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt g (fderiv ℝ F (p t) (y - x) i) t := by
    let q : (Fin d → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
    exact q.hasFDerivAt.comp_hasDerivAt t
      ((hD (p t) (hp t ht)).comp_hasDerivAt t AffineMap.hasDerivAt_lineMap)
  have hend : g 0 = g 1 := by
    simp [g, p, hxy]
  obtain ⟨t, ht, hz⟩ := exists_hasDerivAt_eq_zero zero_lt_one
    (fun t ht => (hg t ht).continuousAt.continuousWithinAt) hend
    (fun t ht => hg t (Ioo_subset_Icc_self ht))
  rw [hdir, map_smul, Pi.smul_apply, smul_eq_mul] at hz
  exact (mul_ne_zero hi (hnz (p t) (hp t (Ioo_subset_Icc_self ht)))) hz

theorem oneCoordinateSubstitution : Specs.OrdinaryV89.oneCoordinateSubstitutionStatement := by
  intro d i U E F hU hConv hC hfixed hnz hE hEU
  have hD (x : Fin d → ℝ) (hx : x ∈ U) : HasFDerivAt F (fderiv ℝ F x) x :=
    (((hC.differentiableOn (by simp)) x hx).differentiableAt
      (hU.mem_nhds hx)).hasFDerivAt
  have hdet (x : Fin d → ℝ) (hx : x ∈ U) :
      (fderiv ℝ F x).det = fderiv ℝ F x (Pi.single i 1) i :=
    det_eq_coordinate_partial i hU hfixed hx (hD x hx)
  have hF := injOn_of_coordinate_replacement i hConv hD hfixed hnz
  obtain ⟨hImage, hNonneg, hReal⟩ := openSubstitution volume hU hC hF hE hEU
  refine ⟨hdet, hImage, ?_, ?_⟩
  · intro g
    rw [hNonneg g]
    exact setLIntegral_congr_fun hE (fun x hx => by rw [hdet x (hEU hx)])
  · intro g
    obtain ⟨hIntegrable, hIntegral⟩ := hReal g
    have hEq : EqOn (fun x => |(fderiv ℝ F x).det| * g (F x))
        (fun x => |fderiv ℝ F x (Pi.single i 1) i| * g (F x)) E :=
      fun x hx => by simp only [hdet x (hEU hx)]
    exact ⟨hIntegrable.trans (integrableOn_congr_fun hEq hE),
      hIntegral.trans (setIntegral_congr_fun hE hEq)⟩

end OrdinaryV89

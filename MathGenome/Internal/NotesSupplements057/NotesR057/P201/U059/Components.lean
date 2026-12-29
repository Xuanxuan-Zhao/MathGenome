import MathGenome.Internal.NotesSupplements057.NotesR057.P201.U059.Objects

noncomputable section
open MeasureTheory P201 P201.SobolevScalars
open scoped InnerProductSpace
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
namespace NotesR057.P201.U059
variable {n : ℕ} (Ω : Domain n)

theorem reH_ae (u : Hℂ Ω) : ∀ᵐ x ∂domainMeasure Ω, reH Ω u x = (u x).re := by
  exact Complex.reCLM.coeFn_compLp u

theorem J_re (u : Vℂ Ω) : Jℝ Ω (reV Ω u) = reH Ω (Jℂ Ω u) := by
  rfl

theorem reV_ae (u : Vℂ Ω) : ∀ᵐ x ∂domainMeasure Ω, Jℝ Ω (reV Ω u) x = (Jℂ Ω u x).re := by
  exact reH_ae Ω _

theorem reV_first_ae (u : Vℂ Ω) : ∀ᵐ x ∂domainMeasure Ω, ∀ j, hFirstDerivative (reV Ω u).val j x = (hFirstDerivative u.val j x).re := by
  exact mapH_first_ae Complex.reCLM u.val

theorem imH_ae (u : Hℂ Ω) : ∀ᵐ x ∂domainMeasure Ω, imH Ω u x = (u x).im := by
  exact Complex.imCLM.coeFn_compLp u

theorem J_im (u : Vℂ Ω) : Jℝ Ω (imV Ω u) = imH Ω (Jℂ Ω u) := by
  rfl

theorem imV_ae (u : Vℂ Ω) : ∀ᵐ x ∂domainMeasure Ω, Jℝ Ω (imV Ω u) x = (Jℂ Ω u x).im := by
  exact imH_ae Ω _

theorem imV_first_ae (u : Vℂ Ω) : ∀ᵐ x ∂domainMeasure Ω, ∀ j, hFirstDerivative (imV Ω u).val j x = (hFirstDerivative u.val j x).im := by
  exact mapH_first_ae Complex.imCLM u.val

theorem ofRealH_ae (u : Hℝ Ω) : ∀ᵐ x ∂domainMeasure Ω, ofRealH Ω u x = (u x : ℂ) := by
  exact Complex.ofRealCLM.coeFn_compLp u

theorem J_ofReal (u : Vℝ Ω) : Jℂ Ω (ofRealV Ω u) = ofRealH Ω (Jℝ Ω u) := by
  rfl

theorem ofRealV_ae (u : Vℝ Ω) : ∀ᵐ x ∂domainMeasure Ω, Jℂ Ω (ofRealV Ω u) x = (Jℝ Ω u x : ℂ) := by
  exact ofRealH_ae Ω _

theorem ofRealV_first_ae (u : Vℝ Ω) : ∀ᵐ x ∂domainMeasure Ω, ∀ j, hFirstDerivative (ofRealV Ω u).val j x = (hFirstDerivative u.val j x : ℂ) := by
  exact mapH_first_ae Complex.ofRealCLM u.val

theorem pairH_ae (u v : Hℝ Ω) : ∀ᵐ x ∂domainMeasure Ω, pairH Ω u v x = (u x : ℂ) + Complex.I * (v x : ℂ) := by
  filter_upwards [Lp.coeFn_add (ofRealH Ω u) (Complex.I • ofRealH Ω v),
    Lp.coeFn_smul Complex.I (ofRealH Ω v), ofRealH_ae Ω u, ofRealH_ae Ω v] with x ha hs hu hv
  change (ofRealH Ω u + Complex.I • ofRealH Ω v) x = _
  rw [ha, Pi.add_apply, hs, Pi.smul_apply, hu, hv]
  rfl

theorem J_pair (u v : Vℝ Ω) : Jℂ Ω (pairV Ω u v) = pairH Ω (Jℝ Ω u) (Jℝ Ω v) := by
  change Jℂ Ω (ofRealV Ω u + Complex.I • ofRealV Ω v) = _
  rw [map_add, map_smul]
  rfl

theorem pairV_ae (u v : Vℝ Ω) : ∀ᵐ x ∂domainMeasure Ω, Jℂ Ω (pairV Ω u v) x = (Jℝ Ω u x : ℂ) + Complex.I * (Jℝ Ω v x : ℂ) := by
  rw [J_pair]
  exact pairH_ae Ω _ _

theorem pairV_first_ae (u v : Vℝ Ω) : ∀ᵐ x ∂domainMeasure Ω, ∀ j, hFirstDerivative (pairV Ω u v).val j x = (hFirstDerivative u.val j x : ℂ) + Complex.I * (hFirstDerivative v.val j x : ℂ) := by
  apply ae_all_iff.mpr
  intro j
  let a := hFirstDerivative (ofRealV Ω u).val j
  let b := hFirstDerivative (ofRealV Ω v).val j
  filter_upwards [Lp.coeFn_add a (Complex.I • b), Lp.coeFn_smul Complex.I b,
    ofRealV_first_ae Ω u, ofRealV_first_ae Ω v] with x ha hs hu hv
  change (a + Complex.I • b) x = _
  rw [ha, Pi.add_apply, hs, Pi.smul_apply, hu j, hv j]
  rfl

theorem reH_pair (u v : Hℝ Ω) : reH Ω (pairH Ω u v) = u := by
  apply Lp.ext
  filter_upwards [reH_ae Ω (pairH Ω u v), pairH_ae Ω u v] with x h hp
  rw [h, hp]
  simp

theorem reV_pair (u v : Vℝ Ω) : reV Ω (pairV Ω u v) = u := by
  apply Subtype.ext
  apply hilbertUnderlyingInjective Ω 1
  change Jℝ Ω (reV Ω (pairV Ω u v)) = _
  rw [J_re, J_pair, reH_pair]
  rfl

theorem imH_pair (u v : Hℝ Ω) : imH Ω (pairH Ω u v) = v := by
  apply Lp.ext
  filter_upwards [imH_ae Ω (pairH Ω u v), pairH_ae Ω u v] with x h hp
  rw [h, hp]
  simp

theorem imV_pair (u v : Vℝ Ω) : imV Ω (pairV Ω u v) = v := by
  apply Subtype.ext
  apply hilbertUnderlyingInjective Ω 1
  change Jℝ Ω (imV Ω (pairV Ω u v)) = _
  rw [J_im, J_pair, imH_pair]
  rfl

theorem reconstructH (z : Hℂ Ω) : z = pairH Ω (reH Ω z) (imH Ω z) := by
  apply Lp.ext
  filter_upwards [pairH_ae Ω (reH Ω z) (imH Ω z), reH_ae Ω z, imH_ae Ω z] with x h hr hi
  rw [h, hr, hi, mul_comm Complex.I, Complex.re_add_im]

theorem reconstructV (z : Vℂ Ω) : z = pairV Ω (reV Ω z) (imV Ω z) := by
  apply Subtype.ext
  exact mapH_reconstruction 1 z.val

theorem paperInnerC_split (z w : Hℂ Ω) : paperInnerC Ω z w =
    ((⟪reH Ω z, reH Ω w⟫_ℝ + ⟪imH Ω z, imH Ω w⟫_ℝ : ℝ) : ℂ) +
    Complex.I * ((⟪imH Ω z, reH Ω w⟫_ℝ - ⟪reH Ω z, imH Ω w⟫_ℝ : ℝ) : ℂ) := by
  change ⟪w, z⟫_ℂ = _
  simp only [L2.inner_def]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm
      (L2.integrable_inner (𝕜 := ℂ) w z),
      ← integral_add (L2.integrable_inner (𝕜 := ℝ) (reH Ω z) (reH Ω w))
        (L2.integrable_inner (𝕜 := ℝ) (imH Ω z) (imH Ω w))]
    apply integral_congr_ae
    filter_upwards [reH_ae Ω z, reH_ae Ω w, imH_ae Ω z, imH_ae Ω w] with x a b c d
    simp only [a, b, c, d, conj_trivial, RCLike.inner_apply, Complex.reCLM_apply,
      Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add]
    rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm
      (L2.integrable_inner (𝕜 := ℂ) w z),
      ← integral_sub (L2.integrable_inner (𝕜 := ℝ) (imH Ω z) (reH Ω w))
        (L2.integrable_inner (𝕜 := ℝ) (reH Ω z) (imH Ω w))]
    apply integral_congr_ae
    filter_upwards [reH_ae Ω z, reH_ae Ω w, imH_ae Ω z, imH_ae Ω w] with x a b c d
    simp only [a, b, c, d, conj_trivial, RCLike.inner_apply, Complex.imCLM_apply,
      Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring

theorem norm_sq_H (z : Hℂ Ω) : ‖z‖ ^ 2 = ‖reH Ω z‖ ^ 2 + ‖imH Ω z‖ ^ 2 := by
  have h := congrArg Complex.re (paperInnerC_split Ω z z)
  change (⟪z, z⟫_ℂ).re = _ at h
  rw [inner_self_eq_norm_sq_to_K] at h
  simpa [real_inner_self_eq_norm_sq, ← Complex.ofReal_pow] using h

theorem norm_sq_V (z : Vℂ Ω) : ‖z‖ ^ 2 = ‖reV Ω z‖ ^ 2 + ‖imV Ω z‖ ^ 2 := by
  change ‖z.val‖ ^ 2 = ‖(mapH10 Complex.reCLM Ω z).val‖ ^ 2 +
    ‖(mapH10 Complex.imCLM Ω z).val‖ ^ 2
  rw [mapH10_inclusion, mapH10_inclusion, fullHilbertNorm, fullHilbertNorm,
    fullHilbertNorm, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro α _
  exact norm_sq_H Ω (P102.U4.sobolevDerivative (P201Specs.hToW ℂ Ω 1 z.val) α)

theorem norm_ofRealH (u : Hℝ Ω) : ‖ofRealH Ω u‖ = ‖u‖ := by
  have h := norm_sq_H Ω (pairH Ω u 0)
  rw [reH_pair, imH_pair, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at h
  have he : pairH Ω u 0 = ofRealH Ω u := by
    change ofRealH Ω u + Complex.I • ofRealH Ω 0 = _
    rw [map_zero, smul_zero, add_zero]
  rw [he] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

theorem norm_ofRealV (u : Vℝ Ω) : ‖ofRealV Ω u‖ = ‖u‖ := by
  have h := norm_sq_V Ω (pairV Ω u 0)
  rw [reV_pair, imV_pair, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at h
  have he : pairV Ω u 0 = ofRealV Ω u := by
    change ofRealV Ω u + Complex.I • ofRealV Ω 0 = _
    rw [map_zero, smul_zero, add_zero]
  rw [he] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

end NotesR057.P201.U059

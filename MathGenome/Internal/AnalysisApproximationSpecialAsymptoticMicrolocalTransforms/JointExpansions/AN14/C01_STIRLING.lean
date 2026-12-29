import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C01_STIRLING
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.StirlingSector
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

noncomputable section
open Complex
namespace JointExpansions.AN14

theorem complexStirling : Specs.complexStirling := by
  refine ⟨slitLogGamma_spec.1, fun z hz => (slitLogGamma_spec.2.1 z hz).2,
    slitLogGamma_spec.2.2, ?_⟩
  intro δ hd hp
  obtain ⟨C, hc, h⟩ := stirlingSector δ hd hp
  refine ⟨C, hc, fun z hz ha => ?_⟩
  unfold slitLogGamma
  rw [sub_right_comm, sub_self, zero_sub, norm_neg]
  exact h z hz ha

private lemma logShift {δ : ℝ} (hd : 0 < δ) {z a : ℂ}
    (hz : 0 < ‖z‖) (ha : |arg z| ≤ Real.pi - δ)
    (hu : ‖a/z‖ ≤ 1/2) (hv : ‖a/z‖ ≤ δ/4) :
    |arg (z+a)| ≤ Real.pi - δ/2 ∧
    ‖log (z+a) - log z‖ ≤ 2 * ‖a/z‖ ∧
    ‖log (z+a) - log z - a/z‖ ≤ ‖a/z‖^2 := by
  have hn := norm_pos_iff.mp hz
  have h1 : 1+a/z ≠ 0 := by
    intro h
    have he : a/z = -1 := by linear_combination h
    rw [he, norm_neg, norm_one] at hu
    norm_num at hu
  have hL := norm_log_one_add_half_le_self hu
  have hi := abs_im_le_norm (log (1+a/z))
  rw [log_im] at hi
  have hs : |arg z + arg (1+a/z)| ≤ Real.pi - δ/2 :=
    (abs_add_le _ _).trans (by linarith)
  have he : log (z+a) = log z + log (1+a/z) := by
    rw [← log_mul hn h1 (by
      rw [abs_le] at hs
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)]
    congr 1
    field_simp
  have hi' := congrArg Complex.im he
  rw [add_im, log_im, log_im, log_im] at hi'
  rw [hi', he, add_sub_cancel_left]
  refine ⟨hs, by linarith [norm_nonneg (a/z)], ?_⟩
  refine (norm_log_one_add_sub_self_le (by linarith : ‖a/z‖ < 1)).trans ?_
  have hb : (1 - ‖a/z‖)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1 - ‖a/z‖)]
    linarith
  linarith [mul_le_mul_of_nonneg_left hb (sq_nonneg ‖a/z‖)]

private def leading (z : ℂ) : ℂ :=
  (z - 1/2) * log z - z + (Real.log (2 * Real.pi) : ℂ) / 2

private def shiftError (z a : ℂ) : ℂ :=
  slitLogGamma (z+a) - (leading z + log z * a)

private lemma uniformShift {δ M : ℝ} (hd : 0 < δ) (hp : δ < Real.pi) (hm : 0 < M) :
    ∃ D R : ℝ, 0 < D ∧ 0 < R ∧ ∀ z : ℂ, R ≤ ‖z‖ → |arg z| ≤ Real.pi - δ →
    ∀ a : ℂ, ‖a‖ ≤ M → z+a ∈ slitPlane ∧ ‖shiftError z a‖ ≤ D / ‖z‖ := by
  obtain ⟨C,hc,h⟩ := complexStirling.2.2.2 (δ/2) (by linarith) (by linarith)
  refine ⟨2*C + 2 + M^2 + (M+1)*(2*M), max 2 (max (2*M) (4*M/δ)),
    by positivity, by positivity, ?_⟩
  intro z hr ha a ham
  rw [max_le_iff, max_le_iff, div_le_iff₀ hd] at hr
  obtain ⟨hr,hM,hδ⟩ := hr
  have hz : 0 < ‖z‖ := by linarith
  have hn := norm_pos_iff.mp hz
  have hw : ‖z‖/2 ≤ ‖z+a‖ := by
    have ht := norm_sub_norm_le z (-a)
    rw [norm_neg, sub_neg_eq_add] at ht
    linarith
  have hw1 : 1 ≤ ‖z+a‖ := by linarith
  have hw0 : 0 < ‖z+a‖ := by linarith
  obtain ⟨hs,hl,ht⟩ := logShift (a := a) hd hz ha
    (by rw [norm_div, div_le_iff₀ hz]; linarith)
    (by rw [norm_div, div_le_iff₀ hz]; linarith)
  refine ⟨mem_slitPlane_iff_arg.mpr
    ⟨ne_of_lt (by linarith [le_abs_self (arg (z+a))]), norm_pos_iff.mp hw0⟩, ?_⟩
  have hrem : ‖slitLogGamma (z+a) - (leading (z+a) + 1/(12*(z+a)))‖ ≤
      2*C / ‖z‖ := by
    apply (h _ hw0 hs).trans
    rw [div_le_div_iff₀ (by positivity) hz]
    have hpow : ‖z+a‖ ≤ ‖z+a‖^3 := le_self_pow₀ hw1 (by decide)
    nlinarith [mul_le_mul_of_nonneg_left (show ‖z‖ ≤ 2*‖z+a‖^3 by linarith) hc.le]
  have hcorr : ‖1/(12*(z+a))‖ ≤ 2 / ‖z‖ := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, div_le_div_iff₀ (by positivity) hz]
    linarith
  have hquad : ‖z * (log (z+a) - log z - a/z)‖ ≤ M^2 / ‖z‖ := by
    rw [norm_mul]
    apply (mul_le_mul_of_nonneg_left ht hz.le).trans
    rw [norm_div, div_pow]
    field_simp
    gcongr
  have hlin : ‖(a-1/2) * (log (z+a) - log z)‖ ≤ (M+1)*(2*M) / ‖z‖ := by
    have hhalf : ‖a-1/2‖ ≤ M+1 := by
      apply (norm_sub_le _ _).trans
      rw [norm_div, norm_one, Complex.norm_ofNat]
      linarith
    rw [norm_mul, mul_div_assoc, mul_div_assoc]
    rw [norm_div] at hl
    exact mul_le_mul hhalf (hl.trans (by gcongr)) (norm_nonneg _) (by positivity)
  have he : shiftError z a =
      slitLogGamma (z+a) - (leading (z+a) + 1/(12*(z+a))) + 1/(12*(z+a)) +
      z * (log (z+a) - log z - a/z) + (a-1/2) * (log (z+a) - log z) := by
    unfold shiftError leading
    rw [mul_sub z _ (a/z), mul_div_cancel₀ _ hn]
    ring
  rw [he, add_div, add_div, add_div]
  exact norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le hrem hcorr) hquad) hlin

theorem gammaRatioSector : Specs.gammaRatioSector := by
  intro δ hd hp A B hA hB
  obtain ⟨M,hM⟩ := (hA.union hB).isBounded.exists_norm_le
  obtain ⟨D,R,hD,hR,h⟩ := uniformShift hd hp (show 0 < max 1 M by positivity)
  refine ⟨4*D, max R (2*D), by positivity, by positivity, ?_⟩
  intro z hz ha a haA b hbB
  obtain ⟨hr,hdz⟩ := max_le_iff.mp hz
  have hz0 := hR.trans_le hr
  obtain ⟨hza,ea⟩ := h z hr ha a ((hM a (Or.inl haA)).trans (le_max_right _ _))
  obtain ⟨hzb,eb⟩ := h z hr ha b ((hM b (Or.inr hbB)).trans (le_max_right _ _))
  let u := shiftError z a - shiftError z b
  have hu : ‖u‖ ≤ 2*D / ‖z‖ := by
    rw [two_mul, add_div]
    exact (norm_sub_le _ _).trans (add_le_add ea eb)
  refine ⟨exp u - 1, ?_, ?_⟩
  · apply (norm_exp_sub_one_le (hu.trans ((div_le_iff₀ hz0).mpr (by linarith)))).trans
    rw [show (4:ℝ)*D = 2*(2*D) by ring, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hu (by norm_num)
  · rw [← complexStirling.2.1 _ hza, ← complexStirling.2.1 _ hzb,
      ← Complex.exp_sub, cpow_def_of_ne_zero (norm_pos_iff.mp hz0),
      add_sub_cancel, ← Complex.exp_add]
    congr 1
    unfold u shiftError
    ring

end JointExpansions.AN14

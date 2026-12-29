import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.C03_NONSTATIONARY
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.TransportIBP

open MeasureTheory Filter
open scoped ContDiff
namespace JointExpansions.AN15
open Transport

private lemma estimateIntegral {d n : ℕ} {K : Set (Space d)} (hK : IsCompact K)
    {φ a b : Space d → ℂ} (hs : tsupport b ⊆ K)
    (hi : ∀ x ∈ tsupport b, 0 ≤ (φ x).im)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ x ∈ tsupport b, ‖b x‖ ≤ M)
    {r : ℝ} (hr : 0 < r)
    (he : (∫ x, Complex.exp (Complex.I * r * φ x) * a x) =
      ((Complex.I * r) ^ n)⁻¹ * ∫ x, Complex.exp (Complex.I * r * φ x) * b x) :
    ‖∫ x, Complex.exp (Complex.I * r * φ x) * a x‖ ≤ M * volume.real K * (r ^ n)⁻¹ := by
  let f := fun x => Complex.exp (Complex.I * r * φ x) * b x
  have off (x) (hx : x ∉ tsupport b) : f x = 0 := by
    simp [f, image_eq_zero_of_notMem_tsupport hx]
  have h : ‖∫ x, f x‖ ≤ M * volume.real K := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := K) (f := f) (fun x hx => off x (fun ht => hx (hs ht)))]
    apply norm_setIntegral_le_of_norm_le_const hK.measure_lt_top
    intro x _
    by_cases hx : x ∈ tsupport b
    · have hex : ‖Complex.exp (Complex.I * r * φ x)‖ ≤ 1 := by
        rw [Complex.norm_exp, Real.exp_le_one_iff]
        simpa [Complex.mul_re, Complex.mul_im] using neg_nonpos.mpr (mul_nonneg hr.le (hi x hx))
      exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hex).trans (hb x hx))
    · simpa [off x hx] using hM
  rw [he, norm_mul, norm_inv, norm_pow, norm_mul, Complex.norm_I, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hr, one_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right h (inv_nonneg.mpr (pow_nonneg hr.le n))

theorem nonstationary :
  ∀ {d : ℕ} (φ a : Space d → ℂ), ContDiff ℝ ∞ a → HasCompactSupport a →
    (∀ x ∈ tsupport a, NearSmooth φ x ∧ 0 ≤ (φ x).im ∧ 0 < energy φ x) →
    ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r →
      ‖∫ x, Complex.exp (Complex.I * r * φ x) * a x‖ ≤ C * (r ^ n)⁻¹ := by
  intro d φ a ha hk hp n
  obtain ⟨hs, ht, he⟩ := transport φ a ha hk
    (fun x hx => ⟨(hp x hx).1, (hp x hx).2.2⟩) n
  have hK : IsCompact (tsupport a) := hk
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hs.continuous.continuousOn
  have h0 : 0 ≤ max M 0 := le_max_right _ _
  refine ⟨max M 0 * volume.real (tsupport a), mul_nonneg h0 measureReal_nonneg, ?_⟩
  intro r hr
  have hr' := lt_of_lt_of_le zero_lt_one hr
  exact estimateIntegral hK ht (fun x hx => (hp x (ht hx)).2.1) h0
    (fun x hx => (hM x (ht hx)).trans (le_max_left _ _)) hr' (he r hr')

theorem nonstationaryUniform :
  ∀ {d : ℕ} (K : Set (Space d)), IsCompact K →
    ∀ (n : ℕ) (c B : ℝ), 0 < c → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (φ a : Space d → ℂ), ContDiff ℝ ∞ a → tsupport a ⊆ K →
      (∀ x ∈ tsupport a, NearSmooth φ x ∧ 0 ≤ (φ x).im ∧ c ^ 2 ≤ energy φ x ∧
        (∀ j, jetBound B x n (partialD j φ)) ∧ jetBound B x n a) →
      ∀ r : ℝ, 1 ≤ r →
        ‖∫ x, Complex.exp (Complex.I * r * φ x) * a x‖ ≤ C * (r ^ n)⁻¹ := by
  intro d K hK n c B hc
  obtain ⟨M, hM, hbound⟩ := Transport.bound d n c B hc
  refine ⟨M * volume.real K, mul_nonneg hM measureReal_nonneg, ?_⟩
  intro φ a ha hk hp r hr
  have hcompact := HasCompactSupport.of_support_subset_isCompact hK ((subset_tsupport a).trans hk)
  obtain ⟨_, ht, he⟩ := transport φ a ha hcompact
    (fun x hx => ⟨(hp x hx).1, (pow_pos hc 2).trans_le (hp x hx).2.2.1⟩) n
  have hr' := lt_of_lt_of_le zero_lt_one hr
  refine estimateIntegral hK (ht.trans hk) (fun x hx => (hp x (ht hx)).2.1)
    hM ?_ hr' (he r hr')
  intro x hx
  obtain ⟨hs, _, hg, hj, hb⟩ := hp x (ht hx)
  exact hbound φ a x hs (Eventually.of_forall fun _ => ha.contDiffAt) hg hj hb

end JointExpansions.AN15

import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.C01_06
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.MellinContinuation
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C01_GAMMA
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.C02_GAMMA_MOMENT

open MeasureTheory Set Filter Topology Asymptotics Complex
namespace JointExpansions.AN16

theorem mellinPoles : Expected.mellinPoles := mellinContinuation

theorem gammaIdentities : Expected.gammaIdentities :=
  ⟨AN14.Gamma_continuation, AN14.Gamma_normalization, AN14.Gamma_simplePole⟩

theorem laplacePower : Expected.laplacePower := by
  refine ⟨fun x hx => (ofReal_log hx.le).symm, ?_⟩
  intro ν hν s hs
  obtain ⟨ha, hi, he⟩ := AN15.laplaceGammaMoment ν hν s hs
  have hn : s ≠ 0 := by intro e; simp [e] at hs
  unfold laplace halfLine
  simp only [neg_mul]
  rw [he, AN14.Gamma_normalization.2.1, cpow_def_of_ne_zero hn, mul_comm (log s)]
  exact ⟨ha, hi, rfl⟩

theorem exponentialMellin : Expected.exponentialMellin := by
  intro s hs
  have h := (AN14.Gamma_halfPlane s hs).1
  refine ⟨?_, ?_, h, congrFun GammaIntegral_eq_mellin s⟩
  · simpa only [MellinConvergent, smul_eq_mul, mul_comm] using GammaIntegral_convergent hs
  · rw [(mellinBridge _ _).1, h, GammaIntegral_eq_mellin]

private lemma expTaylorBound (m : ℕ) :
    (fun x : ℝ => (Real.exp (-x) : ℂ) -
      ∑ k ∈ Finset.range m, (-(x : ℂ)) ^ k / k.factorial)
      =O[𝓝[>] 0] (fun x => x ^ m) := by
  refine IsBigO.of_bound (Real.exp 1) ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))]
    with x hpos hx
  have hx0 : |x| < 1 := by
    exact (abs_of_pos (show 0 < x from hpos)).trans_lt hx
  rw [ofReal_exp, ofReal_neg]
  apply (norm_exp_sub_sum_le_norm_mul_exp _ _).trans
  rw [norm_neg, norm_real, norm_pow, mul_comm (Real.exp 1)]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx0.le) (by positivity)

private lemma expTail (c : ℝ) :
    IntegrableOn (fun x : ℝ => x ^ (c-1) * ‖(Real.exp (-x) : ℂ)‖) (Ioi 1) := by
  have h := (Real.GammaIntegral_convergent (show 0 < max c 1 from lt_of_lt_of_le zero_lt_one (le_max_right _ _))).mono_set
    (Ioi_subset_Ioi (zero_le_one : (0 : ℝ) ≤ 1))
  apply Integrable.mono' h
  · exact (by fun_prop : Measurable (fun x : ℝ => x ^ (c-1) * ‖(Real.exp (-x) : ℂ)‖)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx1 : 1 ≤ x := le_of_lt hx
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  simp only [norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    abs_of_pos (mul_pos (Real.rpow_pos_of_pos hx0 _) (Real.exp_pos _))]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1
    (sub_le_sub (le_max_left c 1) le_rfl)) (Real.exp_pos _).le

private lemma identifyGamma {b : ℝ} (hb : 0 < b) {F : ℂ → ℂ}
    (hm : MeromorphicOn F {s | -b < s.re})
    (he : ∀ s : ℂ, 0 < s.re → F s = mellinTransform (fun x => ↑(Real.exp (-x))) s)
    (s : ℂ) (hs : -b < s.re) : F =ᶠ[𝓝[≠] s] Gamma := by
  have hd : MeromorphicOn (F - Gamma) {s | -b < s.re} :=
    fun z hz => (hm z hz).sub (AN14.Gamma_continuation.1 z)
  have h1 : (1 : ℂ) ∈ {z : ℂ | -b < z.re} := by simp; linarith
  rw [eventuallyEq_iff_sub]
  apply (meromorphicOrderAt_eq_top_iff (f := F - Gamma) (x := s)).mp
  apply hd.meromorphicOrderAt_eq_top_of_isPreconnected
    (convex_halfSpace_re_gt _).isPreconnected h1 hs
  rw [meromorphicOrderAt_eq_top_iff]
  filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_re_gt 0).mem_nhds
    (show 0 < (1 : ℂ).re by simp))] with z hz
  exact sub_eq_zero.mpr ((he z hz).trans (exponentialMellin z hz).2.1)

theorem exponentialContinuation : Expected.exponentialContinuation := by
  intro n
  refine ⟨expTaylorBound _, ?_⟩
  let q : Fin (n+1) → ℝ := fun i => ↑i.val
  let A : Fin (n+1) → ℂ := fun i => (-1 : ℂ)^i.val / i.val.factorial
  let b : ℝ := ↑(n+1 : ℕ)
  let f : ℝ → ℂ := fun x => ↑(Real.exp (-x))
  have hq : StrictMono q := fun i j h => Nat.cast_lt.mpr (show i.val < j.val from h)
  have hb : ∀ i, q i < b := fun i => Nat.cast_lt.mpr i.isLt
  have hl : LocallyIntegrableOn f (Ioi 0) :=
    (continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).continuousOn.locallyIntegrableOn
      measurableSet_Ioi
  have ho : (fun x : ℝ => f x - ∑ i, A i * (x : ℂ) ^ (q i : ℂ))
      =O[𝓝[>] 0] (fun x => x ^ b) := by
    have he (x : ℝ) : (∑ i, A i * (x : ℂ) ^ (q i : ℂ)) =
        ∑ k ∈ Finset.range (n+1), (-(x : ℂ)) ^ k / k.factorial := by
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro i _
      simp only [A, q, ofReal_natCast, cpow_natCast]
      rw [div_mul_eq_mul_div, ← mul_pow, neg_one_mul]
    simp_rw [he, show b = ((n+1 : ℕ) : ℝ) from rfl, Real.rpow_natCast]
    exact expTaylorBound _
  obtain ⟨F, he, hm, _, hp⟩ := mellinPoles n q A b ⊤ f hq hb (WithTop.coe_lt_top _)
    hl ho (fun c _ => expTail c)
  have hF : ∀ s : ℂ, 0 < s.re → F s = mellinTransform f s :=
    fun s hs => (he s (by simpa [q] using hs) (WithTop.coe_lt_top _)).2
  have hM : MeromorphicOn F {s | -b < s.re} := fun z hz => hm z ⟨hz, WithTop.coe_lt_top _⟩
  refine ⟨F, hF, hM, identifyGamma (by positivity) hM hF, ?_⟩
  intro k hk
  let i : Fin (n+1) := ⟨k, Nat.lt_succ_of_le hk⟩
  have hn : A i ≠ 0 := div_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  obtain ⟨⟨H, hh, hH⟩, horder, _⟩ := hp i
  simpa [q, A, i] using And.intro (horder hn) (show ∃ H : ℂ → ℂ, AnalyticAt ℂ H (-(q i : ℂ)) ∧
    ∀ z, F z = H z + A i / (z - -(q i : ℂ)) from ⟨H, hh, hH⟩)

end JointExpansions.AN16

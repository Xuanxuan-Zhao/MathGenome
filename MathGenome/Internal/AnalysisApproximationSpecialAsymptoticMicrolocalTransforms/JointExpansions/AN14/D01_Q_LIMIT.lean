import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.D01_Q_LIMIT
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.UniformQLimit
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.D01_Q_CHU
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Normed.Module.Connected

noncomputable section
open Filter Topology Complex Finset
namespace JointExpansions.AN14
open Specs (qExponent qPair qLower)
open private normFactor nearQ lower_ne joint term_z from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.UniformQLimit

theorem ordinaryQLimit : Specs.ordinaryQLimit := uniformQLimit

private lemma finiteGauss (m : ℕ) (b c : ℂ) :
    gaussSeries (-m) b c 1 = ∑ n ∈ range (m+1), gaussCoeff (-m) b c n := by
  unfold gaussSeries
  rw [ordinaryHypergeometric_eq_tsum]
  trans ∑' n, gaussCoeff (-m) b c n
  · apply tsum_congr
    intro n
    simp only [one_pow, smul_eq_mul, mul_one, gaussCoeff, rising, div_eq_mul_inv, mul_inv_rev]
    ring
  · apply tsum_eq_sum
    intro n hn
    exact (gauss_terminate _ _ _ m n (.inl rfl) (by simp at hn; omega)).1

private lemma exp_nat (q : ℝ) (hq : 0 < q) (j : ℕ) :
    exp ((j : ℂ) * Real.log q) = (q : ℂ)^j := by
  rw [exp_nat_mul, ← ofReal_exp, Real.exp_log hq]

private lemma factorLimit (a : ℂ) (j : ℕ) :
    Tendsto (fun q : ℝ => (1 - qExponent q a * (q : ℂ)^j) / ↑(-Real.log q))
      (𝓝[<] 1) (𝓝 (a+j)) := by
  have ht : Tendsto (fun q : ℝ => -Real.log q) (𝓝[<] 1) (𝓝 0) := by
    have hq : Tendsto (fun q : ℝ => q) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
    simpa using (hq.log one_ne_zero).neg
  apply (normFactor ht (nearQ.mono fun q h => h.2.1.ne')
    (tendsto_const_nhds (x := a+j))).congr'
  filter_upwards [nearQ] with q hq
  simp only [ofReal_neg, neg_neg, qExponent, ← exp_nat q hq.1, ← exp_add]
  ring_nf

theorem terminatingQLimit : Specs.terminatingQLimit := by
  intro m b c hc
  constructor
  · rw [finiteGauss]
    apply tendsto_finsetSum
    intro n _
    let p : GaussParam := (-m,b,c)
    have hq : Tendsto (fun q : ℝ => q) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
    have ht := (joint (tendsto_id (α := ℝ) (x := 𝓝[<] 1))
      (tendsto_const_nhds (x := p)) hc n).mul (hq.ofReal.pow n)
    simp only [ofReal_one, one_pow, mul_one, id_eq] at ht
    apply ht.congr'
    filter_upwards [nearQ] with q hq'
    have he : qExponent q (-m) = ((q : ℂ)^m)⁻¹ := by
      rw [qExponent, neg_mul, exp_neg, exp_nat q hq'.1]
    rw [← term_z]
    simp only [p, qPair, qLower, he]
  · rw [rising_eq_prod, rising_eq_prod]
    simp only [Specs.qProd, ← prod_div_distrib]
    apply tendsto_finsetProd
    intro j _
    have ht := ((factorLimit c j).sub (factorLimit b 0)).div
      (factorLimit c j) (lower_ne hc j)
    rw [Nat.cast_zero, add_zero, show c + j - b = c - b + j by ring] at ht
    apply ht.congr'
    filter_upwards [nearQ] with q hq
    simp only [pow_zero, mul_one, ← sub_div, sub_sub_sub_cancel_left]
    exact div_div_div_cancel_right₀ (ofReal_ne_zero.mpr hq.2.1.ne') _ _

private lemma positiveChu (m : ℕ) (b c : ℂ) (hc : 0 < c.re) :
    gaussSeries (-m) b c 1 = rising (c-b) m / rising c m := by
  obtain ⟨hs, hp⟩ := terminatingQLimit m b c hc
  refine tendsto_nhds_unique (hs.congr' ?_) hp
  filter_upwards [nearQ, self_mem_nhdsWithin] with q hq h1
  have h0 : 0 < ‖(q : ℂ)‖ := by simpa [norm_real, Real.norm_eq_abs, abs_of_pos hq.1] using hq.1
  have hu : ‖(q : ℂ)‖ < 1 := by
    rw [norm_real, Real.norm_eq_abs, abs_of_pos hq.1]
    exact h1
  have hn : ∀ j : ℕ, qExponent q c ≠ ((q : ℂ)^j)⁻¹ := by
    intro j he
    have hh : ‖qExponent q c‖ < 1 := by
      rw [qExponent, norm_exp, Real.exp_lt_one_iff, mul_re, ofReal_re, ofReal_im,
        mul_zero, sub_zero]
      exact mul_neg_of_pos_of_neg hc (neg_pos.mp hq.2.1)
    rw [he, norm_inv, norm_pow] at hh
    exact hh.not_ge (one_le_inv₀ (pow_pos h0 j) |>.mpr (pow_le_one₀ h0.le hu.le))
  have ht := (basicConvergence h0 hu).2.2 ![((q : ℂ)^m)⁻¹, qExponent q b]
    ![qExponent q c] (by intro i; fin_cases i; exact hn)
  rw [← (qChu h0 hu m _ _ hn).1, Specs.basicPhi, (ht.1 0 m rfl q).2.tsum_eq]
  simp [Specs.basicTerm]

theorem ordinaryChu : Specs.ordinaryChu := by
  intro m b c hc
  let U := (Set.range fun j : ℕ => -(j : ℂ))ᶜ
  have hu : IsPreconnected U :=
    ((Set.countable_range fun j : ℕ => -(j : ℂ)).isPathConnected_compl_of_one_lt_rank
      (by rw [rank_real_complex]; norm_num)).isConnected.isPreconnected
  have hn (z : ℂ) (hz : z ∈ U) (n : ℕ) : rising z n ≠ 0 := by
    rw [rising_eq_prod]
    apply prod_ne_zero_iff.mpr
    intro j _ he
    exact hz ⟨j, (eq_neg_of_add_eq_zero_left he).symm⟩
  have hl : AnalyticOnNhd ℂ (fun z => ∑ n ∈ range (m+1), gaussCoeff (-m) b z n) U := by
    intro z hz
    apply Finset.analyticAt_fun_sum
    intro n _
    unfold gaussCoeff
    apply AnalyticAt.fun_div
    · exact analyticAt_const
    · simp only [rising_eq_prod]
      fun_prop
    · exact mul_ne_zero (hn z hz n) (by exact_mod_cast Nat.factorial_ne_zero n)
  have hr : AnalyticOnNhd ℂ (fun z => rising (z-b) m / rising z m) U := by
    intro z hz
    apply AnalyticAt.fun_div
    · simp only [rising_eq_prod]
      fun_prop
    · simp only [rising_eq_prod]
      fun_prop
    · exact hn z hz m
  rw [finiteGauss]
  apply hl.eqOn_of_preconnected_of_eventuallyEq hr hu (z₀ := 1) _ _ (show c ∈ U from
    fun ⟨j, hj⟩ => hc j hj.symm)
  · rintro ⟨j,hj⟩
    exact lower_ne (v := 1) (by simp) j (by rw [← hj]; ring)
  · filter_upwards [continuous_re.continuousAt (lt_mem_nhds
      (show (0 : ℝ) < (1 : ℂ).re by simp))] with z hz
    rw [← finiteGauss, positiveChu m b z hz]

end JointExpansions.AN14

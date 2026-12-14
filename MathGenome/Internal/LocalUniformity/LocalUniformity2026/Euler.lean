import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Euler
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn

namespace LocalUniformity.Euler

open ArithmeticFunction Complex Filter
open scoped Topology

noncomputable abbrev dirichletSeries : ArithmeticSequence → ℂ → ℂ := EulerSpec.dirichletSeries
noncomputable abbrev eulerLogarithm : ArithmeticSequence → ℂ → ℂ := EulerSpec.eulerLogarithm

open EulerSpec hiding dirichletSeries eulerLogarithm

private theorem halfPlane_open : IsOpen rightHalfPlane :=
  isOpen_lt continuous_const continuous_re

private theorem norm_summable {f : ArithmeticSequence} (hf : OneBounded f) {s : ℂ}
    (hs : 1 < s.re) : Summable (fun n ↦ ‖LSeries.term f s n‖) :=
  (LSeriesSummable_of_bounded_of_one_lt_re (fun n hn ↦ hf n (Nat.pos_of_ne_zero hn)) hs).norm

private theorem on_compact {K : Set ℂ} (hK : K ⊆ rightHalfPlane) (hc : IsCompact K) :
    ∃ a : ℝ, 1 < a ∧ ∀ s ∈ K, a ≤ s.re := by
  by_cases h : K.Nonempty
  · obtain ⟨s, hs, hsmin⟩ := hc.exists_isMinOn h continuous_re.continuousOn
    exact ⟨s.re, hK hs, fun z hz ↦ hsmin hz⟩
  · exact ⟨2, by norm_num, fun s hs ↦ (h ⟨s, hs⟩).elim⟩

private theorem lseries_uniform {f : ArithmeticSequence}
    (hsum : ∀ s : ℂ, 1 < s.re → Summable (fun n ↦ ‖LSeries.term f s n‖)) :
    HasSumLocallyUniformlyOn (fun n s ↦ LSeries.term f s n) (LSeries f) rightHalfPlane := by
  apply hasSumLocallyUniformlyOn_of_forall_compact halfPlane_open
  intro K hK hKc
  obtain ⟨a, ha, haK⟩ := on_compact hK hKc
  exact HasSumUniformlyOn.of_norm_le_summable (hsum (a : ℂ) (by simpa using ha))
    (fun n s hs ↦ LSeries.norm_term_le_of_re_le_re f (by simpa using haK s hs) n)

theorem series_convergence : seriesConvergenceStatement := by
  intro f hf
  exact ⟨lseries_uniform fun _ ↦ norm_summable hf, fun _ ↦ norm_summable hf⟩

private noncomputable def summandHom (f : ArithmeticSequence) (hm : CompletelyMultiplicative f)
    (h1 : f 1 = 1) (s : ℂ) : ℕ →*₀ ℂ where
  toFun n := LSeries.term f s n
  map_zero' := LSeries.term_zero f s
  map_one' := by simp [h1]
  map_mul' m n := by
    rcases eq_or_ne m 0 with rfl | hm'
    · simp
    rcases eq_or_ne n 0 with rfl | hn'
    · simp
    simp only [LSeries.term_of_ne_zero (mul_ne_zero hm' hn'), LSeries.term_of_ne_zero hm',
      LSeries.term_of_ne_zero hn', hm m n (Nat.pos_of_ne_zero hm') (Nat.pos_of_ne_zero hn'),
      Nat.cast_mul, ← ofReal_natCast, mul_cpow_ofReal_nonneg m.cast_nonneg n.cast_nonneg]
    ring

private theorem summandHom_prime (f : ArithmeticSequence) (hm : CompletelyMultiplicative f)
    (h1 : f 1 = 1) (p : Nat.Primes) (s : ℂ) :
    summandHom f hm h1 s p = primeTerm f p s := by
  change LSeries.term f s p = _
  rw [LSeries.term_of_ne_zero p.prop.ne_zero, primeTerm, cpow_neg, div_eq_mul_inv]

private theorem primeTerm_bound {f : ArithmeticSequence} (hf : OneBounded f) (p : Nat.Primes)
    {s : ℂ} {a : ℝ} (has : a ≤ s.re) :
    ‖primeTerm f p s‖ ≤ (p : ℝ) ^ (-a) := by
  rw [primeTerm, norm_mul, norm_natCast_cpow_of_pos p.prop.pos, neg_re]
  exact (mul_le_of_le_one_left (by positivity) (hf _ p.prop.pos)).trans
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast p.prop.one_lt.le) (neg_le_neg has))

private theorem primeTerm_half {f : ArithmeticSequence} (hf : OneBounded f) (p : Nat.Primes)
    {s : ℂ} (hs : 1 < s.re) : ‖primeTerm f p s‖ ≤ 1 / 2 := by
  rw [primeTerm, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hf _ p.prop.pos)).trans
    (norm_prime_cpow_le_one_half p hs)

private theorem factor_nonzero {f : ArithmeticSequence} (hf : OneBounded f) (p : Nat.Primes)
    {s : ℂ} (hs : 1 < s.re) : 1 - primeTerm f p s ≠ 0 := by
  intro h
  have hh := primeTerm_half hf p hs
  rw [← sub_eq_zero.mp h, norm_one] at hh
  norm_num at hh

private theorem factor_bound {f : ArithmeticSequence} (hf : OneBounded f) (p : Nat.Primes)
    {s : ℂ} {a : ℝ} (ha : 1 < a) (has : a ≤ s.re) :
    ‖eulerFactor f p s - 1‖ ≤ 2 * (p : ℝ) ^ (-a) := by
  have hs := ha.trans_le has
  have hn : (1 / 2 : ℝ) ≤ ‖1 - primeTerm f p s‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (primeTerm f p s)
    rw [norm_one] at htri
    linarith [primeTerm_half hf p hs]
  have heq : eulerFactor f p s - 1 = primeTerm f p s / (1 - primeTerm f p s) := by
    unfold eulerFactor
    field_simp [factor_nonzero hf p hs]
    ring
  rw [heq, norm_div]
  apply (div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num : (0 : ℝ) < 1 / 2) hn).trans
  linarith [primeTerm_bound hf p has]

theorem euler_product : productStatement := by
  intro f hf hm h1
  have hsum (a : ℝ) (ha : 1 < a) : Summable (fun p : Nat.Primes ↦ 2 * (p : ℝ) ^ (-a)) :=
    (Nat.Primes.summable_rpow.mpr (by linarith)).mul_left 2
  constructor
  · apply hasProdLocallyUniformlyOn_of_forall_compact halfPlane_open
    intro K hK hKc
    obtain ⟨a, ha, haK⟩ := on_compact hK hKc
    have h := (hsum a ha).hasProdUniformlyOn_one_add (f := fun p s ↦ eulerFactor f p s - 1)
      hKc (Eventually.of_forall fun p s hs ↦ factor_bound hf p ha (haK s hs)) (by
        intro p
        have hcts : Continuous (primeTerm f p) := by
          unfold primeTerm
          exact continuous_const.mul
            (continuous_neg.const_cpow (Or.inl (by exact_mod_cast p.prop.ne_zero)))
        exact ((continuous_const.sub hcts).continuousOn.inv₀
          (fun s hs ↦ factor_nonzero hf p (hK hs))).sub continuousOn_const)
    have h' : HasProdUniformlyOn (eulerFactor f) (fun s ↦ ∏' p, eulerFactor f p s) K := by
      simpa only [add_sub_cancel] using h
    refine h'.congr_right fun s hs ↦ ?_
    have hprod := EulerProduct.eulerProduct_completely_multiplicative_hasProd
      (f := summandHom f hm h1 s) (norm_summable hf (hK hs))
    change (∏' p, eulerFactor f p s) = ∑' n, summandHom f hm h1 s n
    simpa only [summandHom_prime, eulerFactor] using hprod.tprod_eq
  · intro s hs
    exact (hsum s.re hs).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun p ↦ factor_bound hf p hs le_rfl)

theorem mangoldt_divisor : mangoldtDivisorStatement := by
  constructor
  · exact fun _ _ ↦ vonMangoldt_sum
  · intro f hm n hn
    calc
      _ = ∑ d ∈ n.divisors, f n * (vonMangoldt d : ℂ) := by
        apply Finset.sum_congr rfl
        intro d hd
        have hdvd := (Nat.mem_divisors.mp hd).1
        have hdpos := Nat.pos_of_dvd_of_pos hdvd hn
        rw [mangoldtTwist, mul_right_comm, ← hm d (n / d) hdpos
          (Nat.div_pos (Nat.le_of_dvd hn hdvd) hdpos), Nat.mul_div_cancel' hdvd]
      _ = _ := by rw [← Finset.mul_sum, ← ofReal_sum, vonMangoldt_sum]

theorem character_agreement : characterAgreementStatement := by
  intro q _ χ s hs
  exact χ.LFunction_eq_LSeries hs

private noncomputable def logCoeff (f : ArithmeticSequence) (n : ℕ) : ℂ :=
  mangoldtTwist f n / (Real.log n : ℂ)

private theorem logCoeff_bounded {f : ArithmeticSequence} (hf : OneBounded f) :
    OneBounded (logCoeff f) := by
  intro n hn
  by_cases h : n = 1
  · simp [h, logCoeff]
  have hl : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  rw [logCoeff, mangoldtTwist, norm_div, norm_mul, Complex.norm_of_nonneg vonMangoldt_nonneg,
    Complex.norm_of_nonneg hl.le, div_le_one hl]
  exact (mul_le_of_le_one_left vonMangoldt_nonneg (hf n hn)).trans vonMangoldt_le_log

private theorem mangoldt_summable {f : ArithmeticSequence} (hf : OneBounded f) {s : ℂ}
    (hs : 1 < s.re) : Summable (fun n ↦ ‖LSeries.term (mangoldtTwist f) s n‖) := by
  refine (LSeriesSummable_vonMangoldt hs).norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) ?_
  intro n
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  apply LSeries.norm_term_le
  simpa [mangoldtTwist, norm_mul] using
    mul_le_of_le_one_left (norm_nonneg (vonMangoldt n : ℂ)) (hf n hn)

private theorem logMul_logCoeff (f : ArithmeticSequence) :
    LSeries.logMul (logCoeff f) = mangoldtTwist f := by
  funext n
  by_cases hn : vonMangoldt n = 0
  · simp [logCoeff, mangoldtTwist, hn]
  have hp := vonMangoldt_pos_iff.mpr (vonMangoldt_ne_zero_iff.mp hn)
  have hlog : (Real.log (n : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (hp.trans_le vonMangoldt_le_log).ne'
  rw [LSeries.logMul, logCoeff]
  -- Cancel the real logarithm on the support of the Mangoldt function.
  rw [← natCast_log]
  field_simp

private theorem map_pow_of_pos {f : ArithmeticSequence} (hm : CompletelyMultiplicative f)
    (h1 : f 1 = 1) {p : ℕ} (hp : 0 < p) (k : ℕ) : f (p ^ k) = f p ^ k := by
  induction k with
  | zero => simpa using h1
  | succ k ih => rw [pow_succ, hm _ _ (pow_pos hp _) hp, ih, ← pow_succ]

private theorem prime_power_logTerm {f : ArithmeticSequence} (hm : CompletelyMultiplicative f)
    (h1 : f 1 = 1) (i : Nat.Primes × ℕ) (s : ℂ) :
    logTerm f i s = LSeries.term (logCoeff f) s (Nat.Primes.prodNatEquiv i : ℕ) := by
  rcases i with ⟨p, k⟩
  change (f p * (p : ℂ) ^ (-s)) ^ (k + 1) / ((k : ℂ) + 1) =
    LSeries.term (logCoeff f) s ((p : ℕ) ^ (k + 1))
  rw [LSeries.term_of_ne_zero (pow_ne_zero _ p.prop.ne_zero), logCoeff, mangoldtTwist,
    vonMangoldt_apply_pow (Nat.succ_ne_zero k), vonMangoldt_apply_prime p.prop,
    map_pow_of_pos hm h1 p.prop.pos, mul_pow]
  have hp : (Real.log (p : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr p.prop.log_ne_zero
  have hk : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  rw [← cpow_nat_mul, natCast_cpow_natCast_mul, cpow_neg]
  push_cast
  rw [Real.log_pow, ofReal_mul]
  push_cast
  have hp' : Complex.log (p : ℂ) ≠ 0 := natCast_log (n := (p : ℕ)) ▸ hp
  field_simp [hp, hp', hk]

private theorem prime_power_summable {g : ArithmeticSequence} {s : ℂ}
    (h : Summable (fun n ↦ ‖LSeries.term g s n‖)) :
    Summable (fun i : Nat.Primes × ℕ ↦ ‖LSeries.term g s (Nat.Primes.prodNatEquiv i : ℕ)‖) :=
  h.comp_injective (Subtype.coe_injective.comp Nat.Primes.prodNatEquiv.injective)

private theorem prime_power_sum {g : ArithmeticSequence} {s : ℂ}
    (h : ∀ n, ¬ IsPrimePow n → g n = 0) :
    (∑' i : Nat.Primes × ℕ, LSeries.term g s (Nat.Primes.prodNatEquiv i : ℕ)) = LSeries g s := by
  rw [Nat.Primes.prodNatEquiv.tsum_eq (fun n ↦ LSeries.term g s (n : ℕ)), LSeries]
  apply tsum_subtype_eq_of_support_subset
  intro n hn
  by_contra hp
  exact hn (by simp [LSeries.term_def, h n hp])

private theorem mangoldt_support (f : ArithmeticSequence) (n : ℕ) (hn : ¬ IsPrimePow n) :
    mangoldtTwist f n = 0 := by
  simp [mangoldtTwist, vonMangoldt_eq_zero_iff.mpr hn]

private theorem logCoeff_support (f : ArithmeticSequence) (n : ℕ) (hn : ¬ IsPrimePow n) :
    logCoeff f n = 0 := by simp [logCoeff, mangoldt_support f n hn]

private theorem eulerLog_eq {f : ArithmeticSequence} (hm : CompletelyMultiplicative f)
    (h1 : f 1 = 1) : eulerLogarithm f = LSeries (logCoeff f) := by
  funext s
  simp only [eulerLogarithm, EulerSpec.eulerLogarithm, prime_power_logTerm hm h1]
  exact prime_power_sum (logCoeff_support f)

private theorem eulerLog_hasDerivAt {f : ArithmeticSequence} (hf : OneBounded f)
    (hm : CompletelyMultiplicative f) (h1 : f 1 = 1) {s : ℂ} (hs : 1 < s.re) :
    HasDerivAt (eulerLogarithm f) (-LSeries (mangoldtTwist f) s) s := by
  have hA : LSeries.abscissaOfAbsConv (logCoeff f) ≤ (1 : EReal) := by
    rw [← EReal.coe_one]
    exact LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
      (fun _ ha ↦ LSeriesSummable_of_bounded_of_one_lt_real (fun n hn ↦
        logCoeff_bounded hf n (Nat.pos_of_ne_zero hn)) ha)
  have hs' : (1 : EReal) < (s.re : EReal) := by exact_mod_cast hs
  rw [eulerLog_eq hm h1, ← logMul_logCoeff f]
  exact LSeries_hasDerivAt (hA.trans_lt hs')

private theorem eulerLog_exp {f : ArithmeticSequence} (hf : OneBounded f)
    (hm : CompletelyMultiplicative f) (h1 : f 1 = 1) {s : ℂ} (hs : 1 < s.re) :
    exp (eulerLogarithm f s) = dirichletSeries f s := by
  have habs := prime_power_summable (norm_summable (logCoeff_bounded hf) hs)
  have hsum : Summable (fun i ↦ logTerm f i s) := by
    simpa only [prime_power_logTerm hm h1] using habs.of_norm
  change exp (∑' i, logTerm f i s) = _
  rw [hsum.tsum_prod]
  simp_rw [logTerm]
  have hTaylor (p : Nat.Primes) :
      (∑' k : ℕ, primeTerm f p s ^ (k + 1) / ((k : ℂ) + 1)) = -log (1 - primeTerm f p s) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (hasSum_taylorSeries_neg_log' ((primeTerm_half hf p hs).trans_lt (by norm_num))).tsum_eq
  simp_rw [hTaylor, ← summandHom_prime f hm h1]
  exact EulerProduct.exp_tsum_primes_log_eq_tsum
    (f := summandHom f hm h1 s) (norm_summable hf hs)

theorem euler_logarithm : logarithmStatement := by
  intro f hf hm h1
  have hf' := logCoeff_bounded hf
  refine ⟨?_, fun s hs ↦ (eulerLog_hasDerivAt hf hm h1 hs).differentiableAt.differentiableWithinAt,
    fun s hs ↦ ⟨?_, eulerLog_exp hf hm h1 hs⟩⟩
  · apply hasSumLocallyUniformlyOn_of_forall_compact halfPlane_open
    intro K hK hKc
    obtain ⟨a, ha, haK⟩ := on_compact hK hKc
    exact HasSumUniformlyOn.of_norm_le_summable
      (prime_power_summable (norm_summable hf' (s := a) (by simpa using ha))) (by
      intro i s hs
      rw [prime_power_logTerm hm h1]
      exact LSeries.norm_term_le_of_re_le_re _ (by simpa using haK s hs) _)
  · simpa only [prime_power_logTerm hm h1] using prime_power_summable (norm_summable hf' hs)

private theorem deriv_logTerm {f : ArithmeticSequence} (hm : CompletelyMultiplicative f)
    (h1 : f 1 = 1) (i : Nat.Primes × ℕ) (s : ℂ) :
    deriv (logTerm f i) s = -(LSeries.term (mangoldtTwist f) s (Nat.Primes.prodNatEquiv i : ℕ)) := by
  have hfun : logTerm f i = fun z ↦ LSeries.term (logCoeff f) z
      (Nat.Primes.prodNatEquiv i : ℕ) := funext (prime_power_logTerm hm h1 i)
  rw [hfun, (LSeries.hasDerivAt_term (logCoeff f) _ s).deriv, logMul_logCoeff]

theorem logarithmic_derivative : logarithmicDerivativeStatement := by
  intro f hf hm h1
  constructor
  · apply hasSumLocallyUniformlyOn_of_forall_compact halfPlane_open
    intro K hK hKc
    obtain ⟨a, ha, haK⟩ := on_compact hK hKc
    refine (HasSumUniformlyOn.of_norm_le_summable
      (f := fun i s ↦ deriv (logTerm f i) s)
      (prime_power_summable (mangoldt_summable hf (s := a) (by simpa using ha))) ?_).congr_right ?_
    · intro i s hs
      rw [deriv_logTerm hm h1, norm_neg]
      exact LSeries.norm_term_le_of_re_le_re _ (by simpa using haK s hs) _
    · intro s _
      simp_rw [deriv_logTerm hm h1]
      rw [tsum_neg, prime_power_sum (mangoldt_support f)]
  · intro s hs
    have hlog := eulerLog_hasDerivAt hf hm h1 hs
    refine ⟨?_, mangoldt_summable hf hs, hlog, ?_⟩
    · simpa only [deriv_logTerm hm h1, norm_neg] using
        prime_power_summable (mangoldt_summable hf hs)
    · have he := eulerLog_exp hf hm h1 hs
      have hEq : (fun z ↦ exp (eulerLogarithm f z)) =ᶠ[𝓝 s] dirichletSeries f := by
        filter_upwards [halfPlane_open.mem_nhds hs] with z hz
        exact eulerLog_exp hf hm h1 hz
      have hd := hlog.cexp.congr_of_eventuallyEq hEq.symm
      change -deriv (dirichletSeries f) s / dirichletSeries f s = _
      rw [hd.deriv, ← he]
      field_simp [exp_ne_zero]

/-- The logarithmic derivative on the open half-plane also applies to the continued
Dirichlet L-function, since it agrees with the L-series on a neighborhood of each point. -/
theorem character_logarithmic_derivative {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    -deriv χ.LFunction s / χ.LFunction s = LSeries (mangoldtTwist (characterSequence χ)) s := by
  have hb : OneBounded (characterSequence χ) := fun n _ ↦ χ.norm_le_one n
  have hm : CompletelyMultiplicative (characterSequence χ) := by
    intro m n _ _
    simp only [characterSequence, Nat.cast_mul, map_mul]
  have h1 : characterSequence χ 1 = 1 := by simp [characterSequence]
  have hEq : χ.LFunction =ᶠ[𝓝 s] dirichletSeries (characterSequence χ) := by
    filter_upwards [halfPlane_open.mem_nhds hs] with z hz
    exact character_agreement q χ z hz
  rw [hEq.deriv_eq, hEq.eq_of_nhds]
  exact (logarithmic_derivative (characterSequence χ) hb hm h1).2 s hs |>.2.2.2

end LocalUniformity.Euler

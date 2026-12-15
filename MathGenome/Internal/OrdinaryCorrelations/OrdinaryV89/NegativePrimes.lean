import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.NegativePrimes
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.NegativeHigh
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.NegativeSeries
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.PositiveConvolution
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CharacterDefs
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ArithDefs
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Batteries.Tactic.OpenPrivate

open Filter Finset
open scoped Topology

namespace OrdinaryV89

noncomputable section

open private weighted_term spectral from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.NegativeHigh
open private twist_norm_le from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.NegativeSeries

private def parameter (X t : ℝ) : ℂ :=
  (↑(1 + 1 / Real.log X : ℝ) : ℂ) - (↑(2 * t : ℝ) : ℂ) * Complex.I

private lemma parameter_re (X t : ℝ) : (parameter X t).re = 1 + 1 / Real.log X := by
  simp [parameter, Complex.mul_re]

private lemma twist_series_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (X t : ℝ) :
    (∑' n : ℕ, if n = 0 then 0 else
      characterTwist χ t n ^ 2 * (((n : ℝ) ^ (-1 - (Real.log X)⁻¹) : ℝ) : ℂ)) =
    LSeries (fun n => characterSequence χ n ^ 2) (parameter X t) := by
  unfold LSeries
  congr 1
  funext n
  by_cases hn : n = 0
  · simp [hn]
  change _ = LSeries.term (fun n => characterSequence χ n ^ 2)
    (spectral (1 + 1 / Real.log X) (2 * t)) n
  rw [ite_eq_right hn, weighted_term _ _ _ (Nat.pos_of_ne_zero hn)]
  simp only [LocalUniformity.characterTwist, LocalUniformity.archimedeanTwist,
    Specs.OrdinaryV89.FirstDifference.phase, mul_pow, ← Complex.exp_nat_mul,
    Nat.cast_ofNat]
  rw [show -(1 + 1 / Real.log X) = -1 - (Real.log X)⁻¹ by simp [one_div, neg_add_eq_sub]]
  have hphase : (2 : ℂ) * ((t : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ)) =
      (↑(2 * t * Real.log (n : ℝ)) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hphase]
  ac_rfl

private lemma distance_eq_prime_sum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {b : ArithmeticSequence} (hb : ∀ p : ℕ, p.Prime → b p = -1) (X t : ℝ) :
    pretentiousDistanceSq b (characterTwist χ t) X =
      ∑ p ∈ LocalUniformity.primesUpTo X, (1 + (characterTwist χ t p).re) / (p : ℝ) := by
  delta pretentiousDistanceSq LocalUniformity.pretentiousDistanceSq
  apply sum_congr rfl
  intro p hp
  rw [hb p ((LocalUniformity.mem_primesUpTo X p).mp hp).1]
  simp [LocalUniformity.conjugate, sub_neg_eq_add]

private lemma prime_sum_at_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {X t : ℕ → ℝ} (hX : Tendsto X atTop atTop) (ht : Tendsto t atTop (𝓝 0))
    {K : ℝ} (hK : ∀ i, (∑ p ∈ LocalUniformity.primesUpTo (X i),
      (1 + (characterTwist χ (t i) p).re) / (p : ℝ)) ≤ K) :
    Summable (fun p : ℕ =>
      (if p.Prime ∧ characterSequence χ p = 1 then 1 else 0) / (p : ℝ)) := by
  classical
  let g (v : ℝ) (p : ℕ) := (1 + (characterTwist χ v p).re) / (p : ℝ)
  have hg (v : ℝ) (p : ℕ) : 0 ≤ g v p := by
    have hre := (abs_le.mp ((Complex.abs_re_le_norm _).trans (twist_norm_le χ v p))).1
    exact div_nonneg (by linarith) (Nat.cast_nonneg _)
  apply summable_of_sum_le (c := K) (fun p => div_nonneg (by split_ifs <;> norm_num)
    (Nat.cast_nonneg _))
  intro s
  let P := s.filter (fun p => p.Prime ∧ characterSequence χ p = 1)
  have hcont : Continuous (fun v => ∑ p ∈ P, g v p) := by
    apply continuous_finsetSum _ fun p _ => ?_
    dsimp only [g, characterTwist, LocalUniformity.characterTwist, LocalUniformity.archimedeanTwist]
    fun_prop
  have hlim : Tendsto (fun i => ∑ p ∈ P, g (t i) p) atTop (𝓝 (∑ p ∈ P, g 0 p)) :=
    hcont.continuousAt.tendsto.comp ht
  have hbound : (∑ p ∈ P, g 0 p) ≤ K := by
    apply le_of_tendsto hlim
    filter_upwards [hX.eventually_ge_atTop ((s.sup id : ℕ) : ℝ)] with i hi
    refine (sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => hg (t i) p)).trans (hK i)
    intro p hp
    obtain ⟨hps, hprime, _⟩ := mem_filter.mp hp
    exact (LocalUniformity.mem_primesUpTo _ _).mpr
      ⟨hprime, (by exact_mod_cast (le_sup (f := id) hps) : (p : ℝ) ≤ (s.sup id : ℕ)) |>.trans hi⟩
  refine le_trans ?_ hbound
  simp only [ite_div, zero_div, ← sum_filter]
  apply sum_le_sum
  intro p hp
  have hpval := (mem_filter.mp hp).2.2
  change (1 : ℝ) / p ≤ g 0 p
  have hzero : characterTwist χ 0 p = 1 := by
    simp [characterTwist, LocalUniformity.characterTwist, LocalUniformity.archimedeanTwist, hpval]
  exact div_le_div_of_nonneg_right (by simp [hzero]) (Nat.cast_nonneg _)

private lemma principal_prime_sum_diverges (q : ℕ) [NeZero q] :
    ¬ Summable (fun p : ℕ =>
      (if p.Prime ∧ characterSequence (1 : DirichletCharacter ℂ q) p = 1
        then 1 else 0) / (p : ℝ)) := by
  classical
  intro h
  apply not_summable_one_div_on_primes
  let f : ℕ → ℝ := fun p => if p ≤ q then 1 / (p : ℝ) else 0
  have hf : Summable f := by
    apply summable_of_hasFiniteSupport
    apply (finite_toSet (range (q + 1))).subset
    intro p hp
    have hp' : p ≤ q := by
      by_contra hle
      exact hp (ite_eq_right hle)
    exact mem_range.mpr (by omega)
  refine (h.add hf).of_nonneg_of_le (fun p => Set.indicator_nonneg (fun _ _ => by positivity) _)
    (fun p => ?_)
  by_cases hp : p.Prime
  · rw [Set.indicator_of_mem (show p ∈ {p | p.Prime} from hp)]
    by_cases hpq : p ≤ q
    · simp only [f, hpq, ite_true]
      exact le_add_of_nonneg_left (div_nonneg (by split_ifs <;> norm_num) (Nat.cast_nonneg _))
    · have hu : IsUnit (p : ZMod q) :=
        (ZMod.isUnit_iff_coprime p q).mpr (hp.coprime_iff_not_dvd.mpr
          (fun hd => hpq (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) hd)))
      have hc : characterSequence (1 : DirichletCharacter ℂ q) p = 1 :=
        MulChar.one_apply hu
      simp [hp, hc, f, hpq]
  · simp [hp, f]
    split_ifs <;> positivity

private lemma no_convergent_frequency {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {X t : ℕ → ℝ} {t₀ c K : ℝ} (hc : 0 < c) (hX : Tendsto X atTop atTop)
    (ht : Tendsto t atTop (𝓝 t₀))
    (hlower : ∀ᶠ i in atTop, c * Real.log (X i) ≤
      ‖LSeries (fun n => characterSequence χ n ^ 2) (parameter (X i) (t i))‖)
    (hK : ∀ i, (∑ p ∈ LocalUniformity.primesUpTo (X i),
      (1 + (characterTwist χ (t i) p).re) / (p : ℝ)) ≤ K) : False := by
  let z₀ : ℂ := 1 - (↑(2 * t₀ : ℝ) : ℂ) * Complex.I
  have hlog := Real.tendsto_log_atTop.comp hX
  have hinv : Tendsto (fun i => 1 / Real.log (X i)) atTop (𝓝 0) :=
    hlog.const_div_atTop 1
  have hσ := tendsto_const_nhds (x := (1 : ℝ)) |>.add hinv
  have hz : Tendsto (fun i => parameter (X i) (t i)) atTop (𝓝 z₀) := by
    have h₁ := Complex.continuous_ofReal.continuousAt.tendsto.comp hσ
    have h₂ := Complex.continuous_ofReal.continuousAt.tendsto.comp (ht.const_mul 2)
    simpa [parameter, z₀] using h₁.sub (h₂.mul_const Complex.I)
  have hL : ∀ᶠ i in atTop, (χ ^ 2).LFunction (parameter (X i) (t i)) =
      LSeries (fun n => characterSequence χ n ^ 2) (parameter (X i) (t i)) := by
    filter_upwards [hlog.eventually_ge_atTop 1] with i hi
    have hs : 1 < (parameter (X i) (t i)).re := by
      rw [parameter_re]
      exact lt_add_of_pos_right _ (one_div_pos.mpr (zero_lt_one.trans_le hi))
    rw [DirichletCharacter.LFunction_eq_LSeries _ hs]
    congr 1
    funext n
    exact χ.pow_apply' two_ne_zero _
  -- The growth of the series rules out continuity at the limiting argument.
  have hpole : z₀ = 1 ∧ χ ^ 2 = 1 := by
    by_contra! hn
    have hcont := ((χ ^ 2).differentiableAt_LFunction z₀
      (or_iff_not_imp_left.mpr (fun h => hn (not_not.mp h)))).continuousAt
    have hnorm := continuous_norm.continuousAt.tendsto.comp (hcont.tendsto.comp hz)
    have hsmall := (tendsto_order.mp hnorm).2 _ (lt_add_one ‖(χ ^ 2).LFunction z₀‖)
    have hlarge := (hlog.const_mul_atTop hc).eventually_ge_atTop
      (‖(χ ^ 2).LFunction z₀‖ + 1)
    obtain ⟨i, hupper, hgrowth, hloweri, hEq⟩ :=
      (hsmall.and (hlarge.and (hlower.and hL))).exists
    change ‖(χ ^ 2).LFunction (parameter (X i) (t i))‖ < _ at hupper
    rw [hEq] at hupper
    exact (hgrowth.trans hloweri).not_gt hupper
  have ht₀ : t₀ = 0 := by
    have h := congrArg Complex.im hpole.1
    simp [z₀, Complex.mul_im] at h
    linarith
  subst t₀
  have hs := prime_sum_at_zero χ hX ht hK
  by_cases hχ : χ = 1
  · subst χ
    exact principal_prime_sum_diverges q hs
  · exact PositiveConvolution.primeReciprocalDiverges χ
      (MulChar.isQuadratic_iff_sq_eq_one.mpr hpole.2) hχ hs

theorem negativePrimes : NegativePrimesSpec.negativePrimesStatement := by
  classical
  intro b hb A hA
  apply (dAtHeight_iff_uniform A b).2
  intro q _ χ K
  by_contra! h
  have hex (n : ℕ) : ∃ X t : ℝ, (n : ℝ) ≤ X ∧ |t| ≤ X ^ A ∧
      (∑ p ∈ LocalUniformity.primesUpTo X, (1 + (characterTwist χ t p).re) / (p : ℝ)) ≤ K := by
    obtain ⟨X, hX, t, ht, hbad⟩ := (frequently_atTop.mp h) (n : ℝ)
    exact ⟨X, t, hX, ht, by rw [← distance_eq_prime_sum χ hb]; exact hbad.le⟩
  choose X t hXt using hex
  have hX : Tendsto X atTop atTop :=
    tendsto_atTop_mono (fun i => (hXt i).1) tendsto_natCast_atTop_atTop
  have hheight (i : ℕ) := (hXt i).2.1
  have hK (i : ℕ) := (hXt i).2.2
  obtain ⟨c, hc, hcLower⟩ := NegativeSeries.seriesLowerBound K
  have hlower : ∀ᶠ i in atTop, c * Real.log (X i) ≤
      ‖LSeries (fun n => characterSequence χ n ^ 2) (parameter (X i) (t i))‖ := by
    filter_upwards [hX.eventually_ge_atTop (Real.exp 1)] with i hi
    simpa only [twist_series_eq] using hcLower q χ (X i) (t i) hi (hK i)
  -- If the frequencies do not escape to infinity, extract a convergent subsequence.
  by_cases hlarge : Tendsto (fun i => |2 * t i|) atTop atTop
  · have hzero := NegativeHigh.negativeHighEstimate q χ A hA atTop X t hX hlarge
      (Eventually.of_forall hheight)
    have hlog := Real.tendsto_log_atTop.comp hX
    have hpos : c ≤ (0 : ℝ) := by
      apply ge_of_tendsto hzero
      filter_upwards [hlower, hlog.eventually_ge_atTop 1] with i hi hlogi
      exact (le_div_iff₀ (zero_lt_one.trans_le hlogi)).mpr hi
    exact hc.not_ge hpos
  · have hbounded : ∃ B : ℝ, ∃ᶠ i in atTop, |2 * t i| < B := by
      simpa only [tendsto_atTop, not_forall, not_eventually, not_le] using hlarge
    obtain ⟨B, hB⟩ := hbounded
    have hI : ∃ᶠ i in atTop, t i ∈ Set.Icc (-(B / 2)) (B / 2) := by
      apply hB.mono
      intro i hi
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hi
      apply abs_le.mp
      linarith
    obtain ⟨t₀, _, φ, hφ, htφ⟩ := isCompact_Icc.tendsto_subseq' hI
    exact no_convergent_frequency χ hc (hX.comp hφ.tendsto_atTop) htφ
      (hφ.tendsto_atTop.eventually hlower) (fun i => hK (φ i))

theorem liouville_dAtHeight : NegativePrimesSpec.liouvilleStatement :=
  negativePrimes liouville LocalUniformity.Arith.liouville_prime

theorem moebius_dAtHeight : NegativePrimesSpec.moebiusStatement :=
  negativePrimes moebius LocalUniformity.Arith.moebius_prime

end
end OrdinaryV89

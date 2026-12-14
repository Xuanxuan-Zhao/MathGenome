import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Sharp
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Base
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ParityExample
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Ordinary
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZPeriodic
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.HeightExample
open Filter Finset Complex
open scoped BigOperators

namespace LocalUniformity.Sharp

open SharpSpec

noncomputable def alpha_conditional : alphaType := SharpSpec.alpha

noncomputable def primeSignFunction_conditional : primeSignType := SharpSpec.primeSign

theorem parity_conditional : parityStatement :=
  ⟨ParityExample.multiplicative, ParityExample.linearCorrelation,
    ParityExample.primitiveVanishing, ParityExample.principalDetection, ParityExample.eulerFactor⟩

theorem height_conditional (h : HeightExampleSpec.heightExampleStatement) : heightStatement := h

private theorem primeSign_mul (X : ℝ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    primeSign X (m * n) = primeSign X m * primeSign X n := by
  unfold primeSign
  rw [((Nat.perm_primeFactorsList_mul hm hn).map _).prod_eq, List.map_append, List.prod_append]

private theorem primeSign_prime (X : ℝ) {p : ℕ} (hp : p.Prime) :
    primeSign X p = if (p : ℝ) ≤ X ^ alpha then 1 else -1 := by
  simp [primeSign, Nat.primeFactorsList_prime hp]

private theorem primeSign_norm (X : ℝ) (n : ℕ) : ‖primeSign X n‖ = 1 := by
  unfold primeSign
  induction n.primeFactorsList with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons, List.prod_cons, norm_mul, ih, mul_one]
    split <;> simp

private theorem alpha_pos : 0 < alpha := Real.exp_pos _
private theorem alpha_lt_one : alpha < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
private theorem half_lt_alpha : 1 / 2 < alpha := by
  unfold alpha
  linarith [Real.add_one_lt_exp (show -(1 / 2 : ℝ) ≠ 0 by norm_num)]

private theorem threshold_atTop : Tendsto (fun X : ℝ => X ^ alpha) atTop atTop :=
  tendsto_rpow_atTop alpha_pos

private theorem threshold_square_eventually :
    ∀ᶠ X : ℝ in atTop, 2 * X < (X ^ alpha) ^ 2 := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_rpow_atTop (show 0 < 2 * alpha - 1 by linarith [half_lt_alpha])).eventually_gt_atTop 2]
    with X hX hpow
  have he : (X ^ alpha) ^ 2 = X * X ^ (2 * alpha - 1) := by
    calc
      _ = X ^ (alpha * (2 : ℝ)) := (Real.rpow_mul_natCast hX.le alpha 2).symm
      _ = X ^ (1 : ℝ) * X ^ (2 * alpha - 1) := by rw [← Real.rpow_add hX]; congr 1; ring
      _ = _ := by rw [Real.rpow_one]
  rw [he]
  nlinarith

private theorem mem_largePrimes {X Z : ℝ} {p : ℕ} :
    p ∈ largePrimes X Z ↔ p.Prime ∧ (p : ℝ) ≤ Z ∧ X ^ alpha < (p : ℝ) := by
  rw [largePrimes, mem_filter, LocalUniformity.mem_primesUpTo]
  tauto

private theorem primeSign_small (X : ℝ) {n : ℕ}
    (h : ∀ p : ℕ, p.Prime → p ∣ n → (p : ℝ) ≤ X ^ alpha) :
    primeSign X n = 1 := by
  unfold primeSign
  have hs : ∀ l : List ℕ,
      (∀ p ∈ l, (p : ℝ) ≤ X ^ alpha) →
      (l.map (fun p : ℕ => if (p : ℝ) ≤ X ^ alpha then (1 : ℂ) else -1)).prod = 1 := by
    intro l
    induction l with
    | nil => simp
    | cons p l ih =>
      intro hl
      simp [hl p (by simp), ih (fun q hq => hl q (by simp [hq]))]
  exact hs _ fun p hp => h p (Nat.prime_of_mem_primeFactorsList hp) (Nat.dvd_of_mem_primeFactorsList hp)

private theorem primeSign_expand {X Z : ℝ} (hZ : Z < (X ^ alpha) ^ 2)
    (hT : 0 ≤ X ^ alpha) {n : ℕ} (hn : 0 < n) (hnZ : (n : ℝ) ≤ Z) :
    primeSign X n = 1 - 2 * ∑ _p ∈ (largePrimes X Z).filter (· ∣ n), (1 : ℂ) := by
  classical
  let s := (largePrimes X Z).filter (· ∣ n)
  change primeSign X n = 1 - 2 * ∑ p ∈ s, (1 : ℂ)
  by_cases hs : s.Nonempty
  · obtain ⟨p, hp⟩ := hs
    obtain ⟨hp', hpZ, hpT⟩ := mem_largePrimes.mp (mem_filter.mp hp).1
    obtain ⟨k, hk⟩ := (mem_filter.mp hp).2
    have hkpos : 0 < k := by by_contra! h; simp [show k = 0 by omega] at hk; omega
    have hkT : (k : ℝ) ≤ X ^ alpha := by
      by_contra! h
      have he : (n : ℝ) = (p : ℝ) * (k : ℝ) := by exact_mod_cast hk
      have hh : (X ^ alpha) ^ 2 < (p : ℝ) * (k : ℝ) := by
        rw [pow_two]
        exact (mul_le_mul_of_nonneg_left h.le hT).trans_lt
          (mul_lt_mul_of_pos_right hpT (Nat.cast_pos.mpr hkpos))
      exact (not_lt_of_ge (hnZ.trans hZ.le)) (he.symm ▸ hh)
    have hsing : s = {p} := by
      ext q
      rw [mem_singleton]
      refine ⟨fun hq => ?_, fun hq => hq ▸ hp⟩
      have hq' := mem_largePrimes.mp (mem_filter.mp hq).1
      have hqdvd : q ∣ p * k := hk ▸ (mem_filter.mp hq).2
      rcases hq'.1.dvd_mul.mp hqdvd with h | h
      · exact (Nat.prime_dvd_prime_iff_eq hq'.1 hp').mp h
      · exact False.elim (not_lt_of_ge ((Nat.cast_le.mpr (Nat.le_of_dvd hkpos h)).trans hkT) hq'.2.2)
    have hsk : primeSign X k = 1 := primeSign_small X fun q _ hq =>
      (Nat.cast_le.mpr (Nat.le_of_dvd hkpos hq)).trans hkT
    rw [hsing, sum_singleton, hk, primeSign_mul X hp'.ne_zero hkpos.ne',
      primeSign_prime X hp', ite_eq_right (not_le.mpr hpT), hsk]
    ring
  · rw [not_nonempty_iff_eq_empty.mp hs, sum_empty, mul_zero, sub_zero]
    apply primeSign_small
    intro p hp hpn
    by_contra! h
    exact hs ⟨p, mem_filter.mpr ⟨mem_largePrimes.mpr
      ⟨hp, (Nat.cast_le.mpr (Nat.le_of_dvd hn hpn)).trans hnZ, h⟩, hpn⟩⟩

private theorem primeMass_mono (X : ℝ) : Monotone (primeMass X) := by
  intro Z W hZW
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hp', hpZ, hpT⟩ := mem_largePrimes.mp hp
    exact mem_largePrimes.mpr ⟨hp', hpZ.trans hZW, hpT⟩
  · intro p _ _
    positivity

private noncomputable def sumRecip (Z : ℝ) : ℝ := ∑ p ∈ primesUpTo Z, (p : ℝ)⁻¹

private theorem primeMass_sub {X Z : ℝ} (h : X ^ alpha ≤ Z) :
    primeMass X Z = sumRecip Z - sumRecip (X ^ alpha) := by
  have he : (primesUpTo Z).filter (fun p : ℕ => (p : ℝ) ≤ X ^ alpha) =
      primesUpTo (X ^ alpha) := by
    ext p
    rw [mem_filter, mem_primesUpTo, mem_primesUpTo]
    exact ⟨fun hp => ⟨hp.1.1, hp.2⟩, fun hp => ⟨⟨hp.1, hp.2.trans h⟩, hp.2⟩⟩
  have hs := sum_filter_add_sum_filter_not (s := primesUpTo Z)
    (p := fun p : ℕ => (p : ℝ) ≤ X ^ alpha) (f := fun p => (p : ℝ)⁻¹)
  simp only [he, not_le] at hs
  unfold primeMass largePrimes sumRecip
  linarith

private theorem tendsto_mertens_error :
    ∃ B : ℝ, Tendsto (fun Z : ℝ => sumRecip Z - Real.log (Real.log Z) - B) atTop (nhds 0) := by
  obtain ⟨B, C, hC, h⟩ := Ordinary.reciprocalMertens
  refine ⟨B, squeeze_zero_norm' (a := fun Z => C / Real.log Z) ?_ ?_⟩
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with Z hZ
    simpa [sumRecip, Real.norm_eq_abs] using h Z hZ
  · simpa [div_eq_mul_inv] using (Real.tendsto_log_atTop.inv_tendsto_atTop).const_mul C

private theorem tendsto_primeMass (c : ℝ) (hc : 1 ≤ c) :
    Tendsto (fun X : ℝ => primeMass X (c * X)) atTop (nhds (1 / 2)) := by
  obtain ⟨B, hB⟩ := tendsto_mertens_error
  have hcpos : 0 < c := by linarith
  have hsc : Tendsto (fun X : ℝ => c * X) atTop atTop := tendsto_id.const_mul_atTop hcpos
  have herr := (hB.comp hsc).sub (hB.comp threshold_atTop)
  have hratio : Tendsto (fun X : ℝ => 1 + Real.log c / Real.log X) atTop (nhds 1) := by
    simpa [div_eq_mul_inv] using
      ((Real.tendsto_log_atTop.inv_tendsto_atTop).const_mul (Real.log c)).const_add 1
  have hl := (hratio.log (by norm_num : (1 : ℝ) ≠ 0)).sub_const (Real.log alpha)
  have hv : Real.log (1 : ℝ) - Real.log alpha = 1 / 2 := by simp [alpha]
  rw [hv] at hl
  refine (herr.add hl).congr' ?_ |> (by simpa using ·)
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
  have hXp : 0 < X := by linarith
  have hlog := Real.log_pos hX
  have ht : X ^ alpha ≤ c * X := by
    calc
      X ^ alpha ≤ X := by
        simpa using (Real.rpow_lt_rpow_of_exponent_lt hX alpha_lt_one).le
      _ ≤ c * X := by nlinarith
  have hlogeq : Real.log (c * X) = (1 + Real.log c / Real.log X) * Real.log X := by
    rw [Real.log_mul hcpos.ne' hXp.ne']
    field_simp
    ring
  have hcp : 0 < 1 + Real.log c / Real.log X := by
    linarith [div_nonneg (Real.log_nonneg hc) hlog.le]
  simp only [Function.comp_apply, primeMass_sub ht]
  rw [hlogeq, Real.log_mul hcp.ne' hlog.ne', Real.log_rpow hXp,
    Real.log_mul alpha_pos.ne' hlog.ne']
  ring

private theorem distance_eq (X : ℝ) :
    pretentiousDistanceSq (primeSign X) (fun _ => 1) X = 2 * primeMass X X := by
  unfold pretentiousDistanceSq primeMass largePrimes
  rw [mul_sum, sum_filter]
  apply sum_congr rfl
  intro p hp
  rw [primeSign_prime X ((mem_primesUpTo X p).mp hp).1]
  by_cases h : (p : ℝ) ≤ X ^ alpha
  · simp [h, not_lt.mpr h, conjugate]
  · norm_num [h, lt_of_not_ge h, conjugate, div_eq_mul_inv]

theorem primeSign_conditional : primeSignStatement := by
  refine ⟨fun X => ⟨fun n _ => (primeSign_norm X n).le,
    fun m n hm hn => primeSign_mul X hm.ne' hn.ne', fun _ hp => primeSign_prime X hp⟩, ?_, ?_⟩
  · filter_upwards [threshold_square_eventually, eventually_ge_atTop (0 : ℝ)] with X hX hX'
    exact fun n hn hnZ => primeSign_expand hX (Real.rpow_nonneg hX' _) hn hnZ
  · simp_rw [distance_eq]
    have h := tendsto_primeMass 1 le_rfl
    simp only [one_mul] at h
    convert h.const_mul (2 : ℝ) using 1
    norm_num

open private sum_initialSegment from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZPeriodic
open private positivePartial_bound from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ParityExample

private theorem char_norm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖characterSequence χ n‖ ≤ 1 := χ.norm_le_one _

private theorem norm_mean {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ‖ZPeriodic.periodMean (characterSequence χ) q‖ ≤ 1 := by
  have hq : 0 < (q : ℝ) := by exact_mod_cast NeZero.pos q
  rw [ZPeriodic.periodMean, norm_div, Complex.norm_natCast, div_le_iff₀ hq, one_mul,
    sum_initialSegment]
  exact (norm_sum_le _ _).trans ((sum_le_sum fun j _ => char_norm χ (j + 1)).trans (by simp))

private theorem char_remainder {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {u : ℝ} (hu : 0 ≤ u) :
    ‖ZPeriodic.remainder (characterSequence χ) q u‖ ≤ 2 * (q : ℝ) + 1 := by
  let m := ZPeriodic.periodMean (characterSequence χ) q
  let a := fun n => (characterSequence χ n - m) / 2
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have ha : Function.Periodic a q := by
    intro n
    simp [a, characterSequence]
  have hcard : ∀ n : ℕ, (initialSegment n).card = n := by
    intro n
    simp [initialSegment, Nat.card_Icc]
  have hs (n : ℕ) : (∑ j ∈ initialSegment n, a j) =
      ((∑ j ∈ initialSegment n, characterSequence χ j) - m * (n : ℂ)) / 2 := by
    simp only [a, ← sum_div, sum_sub_distrib, sum_const, hcard, nsmul_eq_mul]
    ring
  have hz : (∑ n ∈ initialSegment q, a n) = 0 := by
    rw [hs, show m * (q : ℂ) = _ from div_mul_cancel₀ _ hq, sub_self, zero_div]
  have hb : ∀ n, ‖a n‖ ≤ 1 := by
    intro n
    simp only [a, norm_div, norm_ofNat]
    linarith [(norm_sub_le (characterSequence χ n) m).trans
      (add_le_add (char_norm χ n) (norm_mean χ))]
  have hb' := positivePartial_bound a (NeZero.pos q) ha hz hb u
  rw [ZPeriodic.partialSum, hs, norm_div, norm_ofNat] at hb'
  have hf : ‖((⌊u⌋₊ : ℝ) - u)‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [Nat.floor_le hu, Nat.lt_floor_add_one u]
  have he : ZPeriodic.remainder (characterSequence χ) q u =
      ((∑ j ∈ initialSegment ⌊u⌋₊, characterSequence χ j) - m * (⌊u⌋₊ : ℂ)) +
        m * (((⌊u⌋₊ : ℝ) - u : ℝ) : ℂ) := by
    simp only [ZPeriodic.remainder, ZPeriodic.partialSum, ofReal_sub, ofReal_natCast, m]
    ring
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add (by linarith) ?_)
  rw [norm_mul, norm_real]
  exact (mul_le_mul_of_nonneg_right (norm_mean χ) (norm_nonneg _)).trans (by simpa using hf)

private theorem sum_divisibles {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {p : ℕ} (hp : 0 < p) {Z : ℝ} (hZ : 0 ≤ Z) :
    (∑ n ∈ (initialSegment ⌊Z⌋₊).filter (p ∣ ·), characterSequence χ n) =
      characterSequence χ p * ZPeriodic.partialSum (characterSequence χ) (Z / (p : ℝ)) := by
  rw [ZPeriodic.partialSum, mul_sum]
  let t := Z / (p : ℝ)
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  have ht : 0 ≤ t := div_nonneg hZ hp'.le
  symm
  refine sum_bij (fun k _ => p * k) ?_ ?_ ?_ ?_
  · intro k hk
    have hk' := mem_Icc.mp hk
    have hkZ := (Nat.le_floor_iff ht).mp hk'.2
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr
      (mul_ne_zero hp.ne' (by omega)), Nat.le_floor (by
        push_cast
        rw [mul_comm]
        exact (le_div_iff₀ hp').mp hkZ)⟩, dvd_mul_right p k⟩
  · intro i hi j hj hij
    exact Nat.eq_of_mul_eq_mul_left hp hij
  · intro n hn
    obtain ⟨hn', k, rfl⟩ := mem_filter.mp hn
    have hn'' := mem_Icc.mp hn'
    refine ⟨k, mem_Icc.mpr ⟨?_, Nat.le_floor ?_⟩, rfl⟩
    · by_contra! h
      simp [show k = 0 by omega] at hn''
    · apply (le_div_iff₀ hp').mpr
      rw [mul_comm, ← Nat.cast_mul]
      exact (Nat.le_floor_iff hZ).mp hn''.2
  · intro k _
    simp [characterSequence, Nat.cast_mul]

private theorem partial_expand {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {X Z : ℝ} (hZ : 0 ≤ Z) (hsq : Z < (X ^ alpha) ^ 2) (hT : 0 ≤ X ^ alpha) :
    ZPeriodic.partialSum (fun n => primeSign X n * characterSequence χ n) Z =
      ZPeriodic.partialSum (characterSequence χ) Z -
        2 * ∑ p ∈ largePrimes X Z, characterSequence χ p *
          ZPeriodic.partialSum (characterSequence χ) (Z / (p : ℝ)) := by
  classical
  unfold ZPeriodic.partialSum at *
  -- Expand the sign at each positive integer and exchange the two finite sums.
  have he (n : ℕ) (hn : n ∈ initialSegment ⌊Z⌋₊) :
      primeSign X n * characterSequence χ n = characterSequence χ n -
        2 * ∑ p ∈ largePrimes X Z, if p ∣ n then characterSequence χ n else 0 := by
    have hn' := mem_Icc.mp hn
    rw [primeSign_expand hsq hT (by omega) ((Nat.le_floor_iff hZ).mp hn'.2),
      sub_mul, one_mul, mul_assoc, sum_mul, sum_filter]
    refine congrArg (fun z : ℂ => characterSequence χ n - 2 * z) (sum_congr rfl ?_)
    intro p _
    split <;> simp_all
  rw [sum_congr rfl he, sum_sub_distrib, ← mul_sum, sum_comm]
  refine congrArg (fun z : ℂ => (∑ n ∈ initialSegment ⌊Z⌋₊, characterSequence χ n) - 2 * z)
    (sum_congr rfl fun p hp => ?_)
  rw [← sum_filter]
  exact sum_divisibles χ (mem_largePrimes.mp hp).1.pos hZ

private theorem mean_mul_largePrime {q p : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : p.Prime) (hq : q < p) :
    characterSequence χ p * ZPeriodic.periodMean (characterSequence χ) q =
      ZPeriodic.periodMean (characterSequence χ) q := by
  by_cases hχ : χ = 1
  · subst χ
    have hu : IsUnit (p : ZMod q) := (ZMod.isUnit_iff_coprime p q).mpr
      (Nat.coprime_of_lt_prime (NeZero.ne q) hq hp)
    simp [characterSequence, MulChar.one_apply hu]
  · simp [ZPeriodic.nonprincipalMean χ hχ]

private theorem largePrimes_card_le (X Z : ℝ) :
    (largePrimes X Z).card ≤ Nat.primeCounting ⌊Z⌋₊ := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  apply card_le_card
  intro p hp
  have h := mem_largePrimes.mp hp
  exact Nat.mem_primesLE.mpr ⟨Nat.le_floor h.2.1, h.1⟩

theorem characterMean_conditional : characterMeanStatement := by
  intro Q
  let D := 2 * (Q : ℝ) + 1
  refine ⟨2 * D, by dsimp [D]; positivity, ?_⟩
  filter_upwards [threshold_square_eventually, eventually_ge_atTop (1 : ℝ),
      threshold_atTop.eventually_ge_atTop (Q : ℝ)] with X hsq hX hT
  intro Z hXZ hZX q _ χ hq
  let m := ZPeriodic.periodMean (characterSequence χ) q
  let a := characterSequence χ
  let e := ZPeriodic.remainder a q
  let s := largePrimes X Z
  have hZ : 0 ≤ Z := by linarith
  have hR (u : ℝ) (hu : 0 ≤ u) : ‖e u‖ ≤ D :=
    (char_remainder χ hu).trans (by dsimp [D]; gcongr)
  have hsplit (u : ℝ) : ZPeriodic.partialSum a u = e u + m * (u : ℂ) := by
    simp [e, m, a, ZPeriodic.remainder]
  have ht (p : ℕ) (hp : p ∈ s) :
      a p * ZPeriodic.partialSum a (Z / (p : ℝ)) =
        a p * e (Z / (p : ℝ)) + (m * (Z : ℂ)) * ((p : ℝ)⁻¹ : ℂ) := by
    have hh := mem_largePrimes.mp hp
    have hqp : q < p := by exact_mod_cast (lt_of_le_of_lt ((Nat.cast_le.mpr hq).trans hT) hh.2.2)
    rw [hsplit, mul_add, ← mul_assoc, mean_mul_largePrime χ hh.1 hqp, ofReal_div,
      mul_assoc]
    simp only [div_eq_mul_inv, m]
  have he :
      ZPeriodic.partialSum (fun n => primeSign X n * a n) Z -
        m * (Z : ℂ) * (1 - 2 * (primeMass X Z : ℂ)) =
      e Z - 2 * ∑ p ∈ s, a p * e (Z / (p : ℝ)) := by
    rw [partial_expand χ hZ (hZX.trans_lt hsq) (by positivity), hsplit]
    change e Z + m * (Z : ℂ) - 2 * (∑ p ∈ s, a p *
      ZPeriodic.partialSum a (Z / (p : ℝ))) - _ = _
    rw [sum_congr rfl ht, sum_add_distrib, ← mul_sum]
    have hcast : (∑ p ∈ s, ((p : ℝ)⁻¹ : ℂ)) = (primeMass X Z : ℂ) := by
      simp [primeMass, s]
    rw [hcast]
    ring
  have hsum : ‖∑ p ∈ s, a p * e (Z / (p : ℝ))‖ ≤ (s.card : ℝ) * D := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _p ∈ s, D := by
        apply sum_le_sum
        intro p hp
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_right (char_norm χ p) (norm_nonneg _)).trans
          (by rw [one_mul]; exact hR _ (div_nonneg hZ (Nat.cast_nonneg p)))
      _ = _ := by simp
  have hcard : (s.card : ℝ) ≤ Nat.primeCounting ⌊2 * X⌋₊ := by
    exact_mod_cast (largePrimes_card_le X Z).trans
      (Nat.monotone_primeCounting (Nat.floor_mono hZX))
  change ‖ZPeriodic.partialSum (fun n => primeSign X n * a n) Z - _‖ ≤ _
  rw [he]
  calc
    _ ≤ ‖e Z‖ + 2 * ‖∑ p ∈ s, a p * e (Z / (p : ℝ))‖ := by
      simpa only [norm_mul, norm_ofNat] using
        (norm_sub_le (e Z) (2 * ∑ p ∈ s, a p * e (Z / (p : ℝ))))
    _ ≤ D + 2 * ((Nat.primeCounting ⌊2 * X⌋₊ : ℝ) * D) := by
      have hD : 0 ≤ D := by dsimp [D]; positivity
      exact add_le_add (hR _ hZ) (mul_le_mul_of_nonneg_left
        (hsum.trans (mul_le_mul_of_nonneg_right hcard hD)) (by norm_num))
    _ ≤ _ := by dsimp [D]; nlinarith

private theorem eventually_small_primeMass (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∀ Z : ℝ, X ≤ Z → Z ≤ 2 * X → |primeMass X Z - 1 / 2| < δ := by
  have h₁ := Metric.tendsto_nhds.mp (by simpa using tendsto_primeMass 1 le_rfl :
    Tendsto (fun X : ℝ => primeMass X X) atTop (nhds (1 / 2))) δ hδ
  have h₂ := Metric.tendsto_nhds.mp (tendsto_primeMass 2 (by norm_num)) δ hδ
  filter_upwards [h₁, h₂] with X h₁ h₂
  intro Z hXZ hZX
  rw [Real.dist_eq, abs_lt] at h₁ h₂
  rw [abs_lt]
  constructor
  · linarith [primeMass_mono X hXZ]
  · linarith [primeMass_mono X hZX]

private theorem eventually_small_count (K δ : ℝ) (hK : 0 ≤ K) (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, K * (1 + (Nat.primeCounting ⌊2 * X⌋₊ : ℝ)) < δ * X := by
  obtain ⟨A, hA, hπ⟩ := Ordinary.piBound
  have hlog := Real.tendsto_log_atTop.comp
    (tendsto_id.const_mul_atTop (by norm_num : 0 < (2 : ℝ)))
  have hlim : Tendsto (fun X : ℝ => K * (X⁻¹ + (2 * A) * (Real.log (2 * X))⁻¹))
      atTop (nhds 0) := by
    simpa using (tendsto_inv_atTop_zero.add (hlog.inv_tendsto_atTop.const_mul (2 * A))).const_mul K
  filter_upwards [hlim.eventually_lt_const hδ, eventually_ge_atTop (1 : ℝ)] with X hsmall hX
  have hXp : 0 < X := by linarith
  have he : (K * (X⁻¹ + (2 * A) * (Real.log (2 * X))⁻¹)) * X =
      K * (1 + A * ((2 * X) / Real.log (2 * X))) := by
    rw [mul_assoc, add_mul, inv_mul_cancel₀ hXp.ne']
    ring
  have hh := (mul_lt_mul_of_pos_right hsmall hXp)
  rw [he] at hh
  refine lt_of_le_of_lt ?_ hh
  have hp := hπ (2 * X) (by linarith)
  gcongr

theorem characterMeanVanishing_conditional : characterMeanVanishingStatement := by
  intro Q δ hδ
  obtain ⟨K, hK, hmean⟩ := characterMean_conditional Q
  filter_upwards [hmean, eventually_small_count K (δ / 2) hK (by positivity),
      eventually_small_primeMass (δ / 8) (by positivity), eventually_ge_atTop (1 : ℝ)]
      with X hmean hcount hmass hX
  intro q _ χ hq Z hXZ hZX
  let S := ZPeriodic.partialSum (fun n => primeSign X n * characterSequence χ n) Z
  let M := ZPeriodic.periodMean (characterSequence χ) q * (Z : ℂ) *
    (1 - 2 * (primeMass X Z : ℂ))
  have hZ : 0 ≤ Z := by linarith
  have he : 1 - 2 * (primeMass X Z : ℂ) =
      ((-2 * (primeMass X Z - 1 / 2) : ℝ) : ℂ) := by push_cast; ring
  have ht : ‖M‖ ≤ (δ / 2) * X := by
    dsimp [M]
    rw [he, norm_mul, norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hZ, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
    calc
      _ ≤ 1 * (2 * X) * (2 * (δ / 8)) := by
        gcongr
        · exact norm_mean χ
        · exact (hmass Z hXZ hZX).le
      _ = _ := by ring
  calc
    ‖S‖ = ‖(S - M) + M‖ := by rw [sub_add_cancel]
    _ ≤ ‖S - M‖ + ‖M‖ := norm_add_le _ _
    _ ≤ (δ / 2) * X + (δ / 2) * X :=
      add_le_add ((hmean Z hXZ hZX q χ hq).trans hcount.le) ht
    _ = δ * X := by ring

open private sum_twist_bound from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ParityExample

private theorem sample_sum {a : ArithmeticSequence} {X Z : ℝ} (hXZ : X ≤ Z) :
    ∑ n ∈ Ioc ⌊X⌋₊ ⌊Z⌋₊, a n =
      ZPeriodic.partialSum a Z - ZPeriodic.partialSum a X := by
  have he : (initialSegment ⌊Z⌋₊).filter (fun n => n ≤ ⌊X⌋₊) = initialSegment ⌊X⌋₊ := by
    ext n
    simp only [initialSegment, mem_filter, mem_Icc]
    have := Nat.floor_mono hXZ
    omega
  have hf : (initialSegment ⌊Z⌋₊).filter (fun n => ¬ n ≤ ⌊X⌋₊) = Ioc ⌊X⌋₊ ⌊Z⌋₊ := by
    ext n
    simp only [initialSegment, mem_filter, mem_Icc, mem_Ioc]
    omega
  have hs := sum_filter_add_sum_filter_not (s := initialSegment ⌊Z⌋₊)
    (p := fun n => n ≤ ⌊X⌋₊) (f := a)
  rw [he, hf] at hs
  unfold ZPeriodic.partialSum
  linear_combination hs

private theorem twist_bound {a : ArithmeticSequence} {B C X τ : ℝ}
    (hC : |τ| ≤ C) (hX : 1 ≤ X) (hB : 0 ≤ B)
    (hpartial : ∀ Z : ℝ, X ≤ Z → Z ≤ 2 * X → ‖ZPeriodic.partialSum a Z‖ ≤ B) :
    ‖∑ n ∈ ParityExampleSpec.samples X X, a n * archimedeanTwist τ n‖ ≤ (2 + C) * (2 * B) := by
  classical
  let s := ParityExampleSpec.samples X X
  let b : ArithmeticSequence := fun n => if n ∈ s then a n else 0
  have hXX : X ≤ X + X := by linarith
  have hglobal (u : ℝ) : ‖∑ n ∈ Icc 0 ⌊u⌋₊, b n‖ ≤ 2 * B := by
    simp only [b, ← sum_filter]
    by_cases hu : X ≤ u
    · let Z := min u (X + X)
      have hZX : X ≤ Z := le_min hu hXX
      have hZ2 : Z ≤ 2 * X := (min_le_right _ _).trans_eq (by ring)
      have he : (Icc 0 ⌊u⌋₊).filter (· ∈ s) = Ioc ⌊X⌋₊ ⌊Z⌋₊ := by
        ext n
        simp only [s, ParityExampleSpec.samples, mem_Icc, mem_filter, mem_Ioc]
        rcases le_total u (X + X) with h | h
        · rw [show Z = u from min_eq_left h]
          have := Nat.floor_mono h
          omega
        · rw [show Z = X + X from min_eq_right h]
          have := Nat.floor_mono h
          omega
      rw [he, sample_sum hZX]
      have hpartZ := hpartial Z hZX hZ2
      have hpartX := hpartial X le_rfl (show X ≤ 2 * X by linarith)
      exact (norm_sub_le _ _).trans (by linarith)
    · have he : (Icc 0 ⌊u⌋₊).filter (· ∈ s) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro n hn
        have hn' := mem_filter.mp hn
        have hlo := (mem_Ioc.mp hn'.2).1
        exact (not_lt_of_ge ((mem_Icc.mp hn'.1).2.trans (Nat.floor_mono (le_of_not_ge hu)))) hlo
      rw [he, sum_empty, norm_zero]
      linarith
  have h := sum_twist_bound b hC hX hglobal
  have he : (∑ n ∈ s, b n * archimedeanTwist τ n) =
      ∑ n ∈ s, a n * archimedeanTwist τ n := sum_congr rfl fun n hn => by simp [b, hn]
  rw [he] at h
  exact h

theorem dyadicVanishing_conditional : dyadicVanishingStatement := by
  intro Q C _ hC ε hε
  let δ := ε / (4 * (2 + C))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [characterMeanVanishing_conditional Q δ hδ, eventually_ge_atTop (1 : ℝ)] with X hX hX'
  intro q _ χ hq τ hτ
  have hXp : 0 < X := by linarith
  have hb := twist_bound (a := fun n => primeSign X n * characterSequence (star χ) n)
    (τ := -τ) (by simpa only [abs_neg] using hτ) hX' (show 0 ≤ δ * X by positivity) (hX q (star χ) hq)
  simp only [characterSequence, MulChar.star_apply] at hb
  simp only [characterSequence, conjugate]
  rw [norm_div, norm_real, Real.norm_eq_abs, abs_of_pos hXp, div_lt_iff₀ hXp]
  refine hb.trans_lt ?_
  have he : (2 + C) * (2 * (δ * X)) = ε * X / 2 := by
    dsimp [δ]
    field_simp
    ring
  rw [he]
  nlinarith

end LocalUniformity.Sharp

noncomputable def _root_.«LocalUniformity».«Sharp».«alpha» : _root_.«LocalUniformity».«SharpSpec».«alphaType» :=
  @_root_.«LocalUniformity».«Sharp».«alpha_conditional»
theorem _root_.«LocalUniformity».«Sharp».«boundedDistance» : _root_.«LocalUniformity».«SharpSpec».«primeSignStatement» :=
  @_root_.«LocalUniformity».«Sharp».«primeSign_conditional»
theorem _root_.«LocalUniformity».«Sharp».«characterMean» : _root_.«LocalUniformity».«SharpSpec».«characterMeanStatement» :=
  @_root_.«LocalUniformity».«Sharp».«characterMean_conditional»
theorem _root_.«LocalUniformity».«Sharp».«characterMeanVanishing» : _root_.«LocalUniformity».«SharpSpec».«characterMeanVanishingStatement» :=
  @_root_.«LocalUniformity».«Sharp».«characterMeanVanishing_conditional»
theorem _root_.«LocalUniformity».«Sharp».«dyadicVanishing» : _root_.«LocalUniformity».«SharpSpec».«dyadicVanishingStatement» :=
  @_root_.«LocalUniformity».«Sharp».«dyadicVanishing_conditional»
theorem _root_.«LocalUniformity».«Sharp».«height» : _root_.«LocalUniformity».«SharpSpec».«heightStatement» :=
  @_root_.«LocalUniformity».«Sharp».«height_conditional» (@_root_.«LocalUniformity».«HeightExample».«heightExample»)
theorem _root_.«LocalUniformity».«Sharp».«parity» : _root_.«LocalUniformity».«SharpSpec».«parityStatement» :=
  @_root_.«LocalUniformity».«Sharp».«parity_conditional»
noncomputable def _root_.«LocalUniformity».«Sharp».«primeSign» : _root_.«LocalUniformity».«SharpSpec».«primeSignType» :=
  @_root_.«LocalUniformity».«Sharp».«primeSignFunction_conditional»

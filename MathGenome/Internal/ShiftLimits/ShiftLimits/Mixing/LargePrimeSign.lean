import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Mixing.LargePrimeSign
import MathGenome.Internal.ShiftLimits.ShiftLimits.Mixing.MixedMean
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.PrimeCounts

open Filter Finset
open scoped BigOperators Topology

namespace ShiftLimits.Mixing.LargePrimeSign

noncomputable section
open Classical
open LargePrimeSignSpec

def movingPhase : ℕ → Phase := LargePrimeSignSpec.movingPhase

def twoAdicPhase : Phase := LargePrimeSignSpec.twoAdicPhase

private theorem mem_band {N p : ℕ} :
    p ∈ band N ↔ p.Prime ∧ p ≤ N ∧ Real.sqrt (N : ℝ) < (p : ℝ) := by
  constructor
  · intro h
    obtain ⟨hu, hl⟩ := Finset.mem_sdiff.mp h
    obtain ⟨hp, hN⟩ := (LocalUniformity.mem_primesUpTo _ _).mp hu
    exact ⟨hp, by exact_mod_cast hN,
      lt_of_not_ge (fun hh ↦ hl ((LocalUniformity.mem_primesUpTo _ _).mpr ⟨hp, hh⟩))⟩
  · rintro ⟨hp, hN, hl⟩
    exact Finset.mem_sdiff.mpr ⟨(LocalUniformity.mem_primesUpTo _ _).mpr
      ⟨hp, by exact_mod_cast hN⟩, fun hh ↦ (not_le_of_gt hl)
        ((LocalUniformity.mem_primesUpTo _ _).mp hh).2⟩

private theorem prime_value (N : ℕ) {p : ℕ} (hp : p.Prime) :
    movingPhase N p = if p ∈ band N then -1 else 1 :=
  Phase.ofPrimeValues_apply_prime _ _ hp

private theorem square_gt {N p : ℕ} (hp : p ∈ band N) : N < p ^ 2 := by
  have hlt := (mem_band.mp hp).2.2
  have hs := Real.sq_sqrt (show 0 ≤ (N : ℝ) by positivity)
  have hs0 := Real.sqrt_nonneg (N : ℝ)
  exact_mod_cast (show (N : ℝ) < (p : ℝ) ^ 2 by nlinarith)

private theorem unique_divisor {N n p q : ℕ} (hn : 0 < n) (hnN : n ≤ N)
    (hp : p ∈ band N) (hq : q ∈ band N) (hpn : p ∣ n) (hqn : q ∣ n) : p = q := by
  by_contra hne
  have hcop := (mem_band.mp hp).1.coprime_iff_not_dvd.mpr
    (fun hd ↦ hne (((Nat.dvd_prime (mem_band.mp hq).1).mp hd).resolve_left
      (mem_band.mp hp).1.ne_one))
  have hprod := Nat.le_of_dvd hn (hcop.mul_dvd_of_dvd_of_dvd hpn hqn)
  have hp2 := square_gt hp
  have hq2 := square_gt hq
  rcases le_total p q with h | h
  · apply (not_le_of_gt hp2)
    exact (show p ^ 2 ≤ p * q by simpa [pow_two] using Nat.mul_le_mul_left p h).trans
      (hprod.trans hnN)
  · apply (not_le_of_gt hq2)
    exact (show q ^ 2 ≤ p * q by simpa [pow_two] using Nat.mul_le_mul_right q h).trans
      (hprod.trans hnN)

theorem divisor_count : LargePrimeSignSpec.divisorCount := by
  intro N n hn hnN
  apply card_le_one.mpr
  intro p hp q hq
  obtain ⟨hp, hpn⟩ := mem_filter.mp hp
  obtain ⟨hq, hqn⟩ := mem_filter.mp hq
  exact unique_divisor hn hnN hp hq hpn hqn

private theorem sign_eq_ite {N n : ℕ} (hn : 0 < n) (hnN : n ≤ N) :
    movingPhase N n = if hasLargePrime N n then -1 else 1 := by
  change n.factorization.prod (fun p k ↦ (if p ∈ band N then (-1 : Circle) else 1) ^ k) = _
  classical
  by_cases hd : hasLargePrime N n
  · obtain ⟨q, hq, hqn⟩ := hd
    have hqp := (mem_band.mp hq).1
    have hqk : n.factorization q = 1 := by
      have hlow := hqp.factorization_pos_of_dvd hn.ne' hqn
      have hu : ¬ 2 ≤ n.factorization q := fun h ↦
        (not_le_of_gt (square_gt hq)) ((Nat.le_of_dvd hn
          ((hqp.pow_dvd_iff_le_factorization hn.ne').2 h)).trans hnN)
      omega
    rw [ite_eq_left ⟨q, hq, hqn⟩, Finsupp.prod,
      prod_eq_single q, hqk, ite_eq_left hq, pow_one]
    · intro p hp hpq
      have hpn : p ∣ n := Nat.dvd_of_factorization_pos (Finsupp.mem_support_iff.mp hp)
      have : p ∉ band N := fun hm ↦ hpq (unique_divisor hn hnN hm hq hpn hqn)
      simp [this]
    · intro h
      exact (h (Finsupp.mem_support_iff.mpr (by simp [hqk]))).elim
  · rw [ite_eq_right hd, Finsupp.prod]
    apply prod_eq_one
    intro p hp
    have : p ∉ band N := fun hm ↦ hd ⟨p, hm,
      Nat.dvd_of_factorization_pos (Finsupp.mem_support_iff.mp hp)⟩
    simp [this]

theorem indicator : LargePrimeSignSpec.indicator := by
  intro N n hn hnN
  change (1 - (movingPhase N n : ℂ)) / 2 = _
  rw [sign_eq_ite hn hnN]
  split <;> norm_num

private theorem neg_iff {N n : ℕ} (hn : 0 < n) (hnN : n ≤ N) :
    movingPhase N n = -1 ↔ hasLargePrime N n := by
  rw [sign_eq_ite hn hnN]
  by_cases h : hasLargePrime N n
  · simp [h]
  · simp [h, show (1 : Circle) ≠ -1 from fun H ↦ by
      have := congrArg (fun z : Circle ↦ (z : ℂ)) H
      norm_num at this]

private theorem neg_count (N : ℕ) :
    #((Icc 1 N).filter (fun n ↦ movingPhase N n = -1)) = ∑ p ∈ band N, N / p := by
  let multiples (p : ℕ) := (Icc 1 N).filter (p ∣ ·)
  have hset : (Icc 1 N).filter (fun n ↦ movingPhase N n = -1) =
      (band N).biUnion multiples := by
    ext n
    simp only [mem_filter, mem_Icc, mem_biUnion, multiples]
    constructor
    · rintro ⟨⟨hn, hnN⟩, hs⟩
      obtain ⟨p, hp, hpn⟩ := (neg_iff hn hnN).mp hs
      exact ⟨p, hp, ⟨hn, hnN⟩, hpn⟩
    · rintro ⟨p, hp, ⟨hn, hnN⟩, hpn⟩
      exact ⟨⟨hn, hnN⟩, (neg_iff hn hnN).mpr ⟨p, hp, hpn⟩⟩
  rw [hset, card_biUnion]
  · apply sum_congr rfl
    intro p _
    have hi : Icc 1 N = Ioc 0 N := by ext n; simp; omega
    simpa only [multiples, hi] using Nat.Ioc_filter_dvd_card_eq_div N p
  · intro p hp q hq hpq
    apply disjoint_left.mpr
    intro n hnp hnq
    obtain ⟨hn, hpn⟩ := mem_filter.mp hnp
    exact hpq (unique_divisor (mem_Icc.mp hn).1 (mem_Icc.mp hn).2 hp hq hpn (mem_filter.mp hnq).2)

private theorem reciprocal_limit :
    Tendsto (fun N : ℕ ↦ ∑ p ∈ band N, (p : ℝ)⁻¹) atTop (𝓝 (Real.log 2)) := by
  obtain ⟨C, _, hC⟩ := OrdinaryV89.PrimeCounts.reciprocalPrimeInterval
  have H : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (show Tendsto (fun N : ℕ ↦ C / (1 / 2 * Real.log (N : ℝ))) atTop (𝓝 0) from
      tendsto_const_nhds.div_atTop (H.const_mul_atTop (by norm_num : (0 : ℝ) < 1/2)))
  filter_upwards [eventually_ge_atTop 9] with N hN
  have hN' : (9 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h3 : (3 : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith
  have hxy : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [mul_nonneg (show 0 ≤ (N : ℝ) - 1 by linarith)
      (show 0 ≤ (N : ℝ) by positivity)]
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hh := hC _ _ h3 hxy
  have he : Real.log (N : ℝ) / (Real.log (N : ℝ) / 2) = 2 := by
    field_simp
  rw [Real.log_sqrt (by positivity), he] at hh
  change |(∑ p ∈ band N, (p : ℝ)⁻¹) - Real.log 2| ≤ C / (1 / 2 * Real.log N)
  rw [show (1 / 2 : ℝ) * Real.log N = Real.log N / 2 by ring]
  exact hh

private theorem floor_error_limit :
    Tendsto (fun N : ℕ ↦
      (∑ p ∈ band N, ((N / p : ℕ) : ℝ)) / (N : ℝ) -
        ∑ p ∈ band N, (p : ℝ)⁻¹) atTop (𝓝 0) := by
  obtain ⟨C, hC, h⟩ := OrdinaryV89.PrimeCounts.piBound
  have H : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (tendsto_const_nhds.div_atTop H : Tendsto (fun N : ℕ ↦ C / Real.log (N : ℝ)) _ _)
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hcard : ((band N).card : ℝ) ≤ C * ((N : ℝ) / Real.log (N : ℝ)) := by
    apply le_trans _ (by simpa using h (N : ℝ) (by exact_mod_cast hN))
    exact_mod_cast (show (band N).card ≤ Nat.primeCounting N by
      rw [← Nat.primesLE_card_eq_primeCounting]
      exact card_le_card fun p hp ↦ Nat.mem_primesLE.mpr
        ⟨(mem_band.mp hp).2.1, (mem_band.mp hp).1⟩)
  have hsum : (∑ p ∈ band N, (p : ℝ)⁻¹) = (∑ p ∈ band N, (N : ℝ) / (p : ℝ)) / (N : ℝ) := by
    rw [sum_div]
    exact sum_congr rfl fun p hp ↦ by field_simp [(show (p : ℝ) ≠ 0 by
      exact_mod_cast (mem_band.mp hp).1.ne_zero)]
  rw [sub_zero, hsum, ← sub_div, norm_div, Real.norm_of_nonneg hN0.le, ← sum_sub_distrib]
  calc
    _ ≤ (∑ p ∈ band N, ‖((N / p : ℕ) : ℝ) - (N : ℝ) / (p : ℝ)‖) / (N : ℝ) :=
      div_le_div_of_nonneg_right (norm_sum_le _ _) hN0.le
    _ ≤ ((band N).card : ℝ) / (N : ℝ) := by
      gcongr
      rw [← show (∑ _ ∈ band N, (1 : ℝ)) = ((band N).card : ℝ) by simp]
      apply sum_le_sum
      intro p hp
      rw [Real.norm_eq_abs, abs_le]
      have hfloor : ⌊(N : ℝ) / (p : ℝ)⌋₊ = N / p := by rw [Nat.floor_div_natCast, Nat.floor_natCast]
      have h₁ := Nat.floor_le (show 0 ≤ (N : ℝ) / (p : ℝ) by positivity)
      have h₂ := Nat.lt_floor_add_one ((N : ℝ) / (p : ℝ))
      rw [hfloor] at h₁ h₂
      constructor <;> linarith
    _ ≤ C / Real.log (N : ℝ) := by
      rw [div_le_iff₀ hN0]
      convert hcard using 1
      ring

theorem first_site : LargePrimeSignSpec.firstSite := by
  have heq (N : ℕ) : prefixProbability N (fun n ↦ movingPhase N n = -1) =
      (∑ p ∈ band N, ((N / p : ℕ) : ℝ)) / (N : ℝ) := by
    simp only [prefixProbability, neg_count, Nat.cast_sum]
  refine ⟨fun N _ ↦ heq N, ?_⟩
  change Tendsto (fun N ↦ prefixProbability N (fun n ↦ movingPhase N n = -1)) atTop _
  simp_rw [heq]
  simpa only [sub_add_cancel, zero_add] using floor_error_limit.add reciprocal_limit

private theorem delta_eq (N : ℕ) :
    Phase.delta N (movingPhase N) 1 = 4 * ∑ p ∈ band N, (p : ℝ)⁻¹ := by
  rw [mul_sum, Phase.delta]
  have hb : band N ⊆ (Icc 1 N).filter Nat.Prime := by
    intro p hp
    obtain ⟨hp', hpN, _⟩ := mem_band.mp hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp'.one_lt.le, hpN⟩, hp'⟩
  rw [← sum_subset hb]
  · apply sum_congr rfl
    intro p hp
    rw [prime_value N (mem_band.mp hp).1, ite_eq_left hp]
    change ‖((-1 : Circle) : ℂ) - ((1 : Circle) : ℂ)‖ ^ 2 / (p : ℝ) = _
    norm_num [show (-1 : ℂ) - 1 = -(2 : ℂ) by ring, div_eq_mul_inv]
  · intro p hp hpb
    rw [prime_value N (mem_filter.mp hp).2, ite_eq_right hpb]
    simp

theorem row_properties : LargePrimeSignSpec.rowProperties := by
  have hd : Tendsto (fun N ↦ Phase.delta N (movingPhase N) 1) atTop
      (𝓝 (4 * Real.log 2)) := by
    simpa only [delta_eq] using tendsto_const_nhds.mul reciprocal_limit
  refine ⟨?_, ?_, hd⟩
  · intro p hp
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (p ^ 2)] with N hN
    have hn : p ∉ band N := fun h ↦ (not_lt_of_ge hN) (square_gt h)
    exact (prime_value N hp).trans (ite_eq_right hn) |>.symm
  · obtain ⟨C, hC⟩ := (Filter.Tendsto.bddAbove_range hd)
    exact ⟨C, fun N ↦ hC ⟨N, rfl⟩⟩


private theorem twoAdic_apply (n : ℕ) : twoAdicPhase n = (-1 : Circle) ^ n.factorization 2 := by
  change n.factorization.prod (fun p k ↦ (if p = 2 then (-1 : Circle) else 1) ^ k) = _
  rw [Finsupp.prod_eq_single 2]
  · simp
  · intro p _ hp
    simp [hp]
  · simp

private theorem circle_one_ne_neg_one : (1 : Circle) ≠ -1 := fun h ↦ by
  have := congrArg (fun z : Circle ↦ (z : ℂ)) h
  norm_num at this

private theorem twoAdic_neg_dvd {n : ℕ} (hn : twoAdicPhase n = -1) : 2 ∣ n := by
  by_contra h
  rw [twoAdic_apply, Nat.factorization_eq_zero_of_not_dvd h, pow_zero] at hn
  exact circle_one_ne_neg_one hn

private theorem twoAdic_sign (n : ℕ) : twoAdicPhase n = 1 ∨ twoAdicPhase n = -1 := by
  rw [twoAdic_apply]
  induction n.factorization 2 with
  | zero => exact Or.inl (pow_zero _)
  | succ k ih =>
    rw [pow_succ]
    rcases ih with h | h
    · right
      simp [h]
    · left
      simp [h]

private theorem twoAdic_twice {n : ℕ} (hn : 0 < n) :
    twoAdicPhase (2 * n) = -1 ↔ twoAdicPhase n ≠ -1 := by
  have h2 : twoAdicPhase 2 = -1 := Phase.ofPrimeValues_apply_prime _ _ Nat.prime_two
  rw [twoAdicPhase.map_mul (by decide) hn, h2]
  rcases twoAdic_sign n with h | h
  · simp [h, circle_one_ne_neg_one]
  · simp [h, circle_one_ne_neg_one]

private def fixedNegCount (N : ℕ) : ℕ :=
  #((Icc 1 N).filter (fun n ↦ twoAdicPhase n = -1))

private theorem fixed_count_recurrence (N : ℕ) :
    fixedNegCount N + fixedNegCount (N / 2) = N / 2 := by
  have he :
      (Icc 1 N).filter (fun n ↦ twoAdicPhase n = -1) =
        ((Icc 1 (N / 2)).filter (fun n ↦ twoAdicPhase n ≠ -1)).image (2 * ·) := by
    ext n
    simp only [mem_filter, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨hn, hN⟩, hs⟩
      obtain ⟨k, rfl⟩ := twoAdic_neg_dvd hs
      exact ⟨k, ⟨⟨by omega, by omega⟩, (twoAdic_twice (by omega)).mp hs⟩, rfl⟩
    · rintro ⟨k, ⟨⟨hk, hN⟩, hs⟩, rfl⟩
      exact ⟨⟨by omega, by omega⟩, (twoAdic_twice hk).mpr hs⟩
  unfold fixedNegCount
  rw [he, card_image_of_injective _ (by intro a b hab; change 2 * a = 2 * b at hab; omega)]
  rw [add_comm, card_filter_add_card_filter_not]
  simp

private theorem fixed_count_error (N : ℕ) :
    |3 * (fixedNegCount N : ℝ) - N| ≤ 8 * Real.sqrt (N : ℝ) := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hN : N = 0
    · subst N
      simp [fixedNegCount]
    have hpos : 0 < N := Nat.pos_of_ne_zero hN
    have hn' : 1 ≤ (N : ℝ) := by exact_mod_cast hpos
    have hd : (2 : ℝ) * ((N / 2 : ℕ) : ℝ) ≤ N := by
      exact_mod_cast (show 2 * (N / 2) ≤ N by omega)
    have hd' : (N : ℝ) ≤ 2 * ((N / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (show N ≤ 2 * (N / 2) + 1 by omega)
    have hs : Real.sqrt ((N / 2 : ℕ) : ℝ) ≤ 3 / 4 * Real.sqrt (N : ℝ) := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [Real.sq_sqrt (show 0 ≤ (N : ℝ) by positivity)]
    have h1s : 1 ≤ Real.sqrt (N : ℝ) := Real.one_le_sqrt.mpr hn'
    have hr := ih (N / 2) (by omega)
    have hrec : (fixedNegCount N : ℝ) + (fixedNegCount (N / 2) : ℝ) =
        ((N / 2 : ℕ) : ℝ) := by exact_mod_cast fixed_count_recurrence N
    calc
      |3 * (fixedNegCount N : ℝ) - N| =
          |(2 * ((N / 2 : ℕ) : ℝ) - N) -
            (3 * (fixedNegCount (N / 2) : ℝ) - ((N / 2 : ℕ) : ℝ))| := by
        congr 1
        linarith
      _ ≤ |2 * ((N / 2 : ℕ) : ℝ) - N| +
          |3 * (fixedNegCount (N / 2) : ℝ) - ((N / 2 : ℕ) : ℝ)| := abs_sub _ _
      _ ≤ 8 * Real.sqrt (N : ℝ) := by
        rw [abs_of_nonpos (by linarith : 2 * ((N / 2 : ℕ) : ℝ) - N ≤ 0)]
        linarith

private theorem fixed_density :
    Tendsto (fun N ↦ prefixProbability N (fun n ↦ twoAdicPhase n = -1)) atTop (𝓝 (1 / 3)) := by
  have H : Tendsto (fun N : ℕ ↦ Real.sqrt (N : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (show Tendsto (fun N : ℕ ↦ (8 / 3 : ℝ) / Real.sqrt (N : ℝ)) atTop (𝓝 0) from
      tendsto_const_nhds.div_atTop H)
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  change ‖(fixedNegCount N : ℝ) / (N : ℝ) - 1 / 3‖ ≤ _
  rw [show (fixedNegCount N : ℝ) / (N : ℝ) - 1 / 3 =
    (3 * (fixedNegCount N : ℝ) - N) / (3 * (N : ℝ)) by field_simp]
  rw [norm_div, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : 0 ≤ 3 * (N : ℝ))]
  calc
    _ ≤ 8 * Real.sqrt (N : ℝ) / (3 * (N : ℝ)) :=
      div_le_div_of_nonneg_right (fixed_count_error N) (by positivity)
    _ = _ := by
      have hsq := Real.sq_sqrt hN'.le
      field_simp
      nlinarith

theorem fixed_contrast : LargePrimeSignSpec.fixedContrast := by
  have hp2 : twoAdicPhase 2 = -1 := Phase.ofPrimeValues_apply_prime _ _ Nat.prime_two
  refine ⟨twoAdic_apply, ?_, ?_, fixed_density, ?_⟩
  · refine ⟨2, fun N ↦ ?_⟩
    unfold Phase.delta
    calc
      _ ≤ ∑ p ∈ (Icc 1 N).filter Nat.Prime, if p = 2 then (2 : ℝ) else 0 := by
        apply sum_le_sum
        intro p hp
        change ‖(twoAdicPhase p : ℂ) - 1‖ ^ 2 / (p : ℝ) ≤ _
        have hval : twoAdicPhase p = if p = 2 then -1 else 1 :=
          Phase.ofPrimeValues_apply_prime _ _ (mem_filter.mp hp).2
        rw [hval]
        split <;> rename_i h
        · subst p
          norm_num [show (-1 : ℂ) - 1 = -(2 : ℂ) by ring]
        · simp
      _ ≤ 2 := by rw [sum_ite_eq']; split <;> norm_num
  · intro h
    have H := h 2 Nat.prime_two
    change Tendsto (fun _ : ℕ ↦ twoAdicPhase 2) atTop (𝓝 (1 : Circle)) at H
    exact circle_one_ne_neg_one ((tendsto_nhds_unique tendsto_const_nhds H).symm.trans hp2)
  · intro n h
    have hdn := twoAdic_neg_dvd h.1
    have hds := twoAdic_neg_dvd h.2
    exact Nat.prime_two.not_dvd_one (by simpa using Nat.dvd_sub hds hdn)


private def eventIndicator (P : Prop) : ℂ := if P then 1 else 0

private theorem mean_indicator (N : ℕ) (P : ℕ → Prop) :
    Phase.mean N (fun n ↦ eventIndicator (P n)) = (prefixProbability N P : ℂ) := by
  simp [Phase.mean, prefixProbability, eventIndicator]

private theorem mean_one (N : ℕ) (hN : N ≠ 0) :
    Phase.mean N (1 : Phase).toArithmeticSequence = 1 := by
  simp [Phase.mean, Phase.toArithmeticSequence, hN]

private theorem mean_moving :
    Tendsto (fun N ↦ Phase.mean N (movingPhase N).toArithmeticSequence) atTop
      (𝓝 (1 - 2 * (Real.log 2 : ℂ))) := by
  have hp := Complex.continuous_ofReal.continuousAt.tendsto.comp first_site.2
  apply (tendsto_const_nhds.sub (tendsto_const_nhds.mul hp)).congr'
  filter_upwards [eventually_gt_atTop 0] with N hN
  change 1 - 2 * (prefixProbability N (fun n ↦ movingPhase N n = -1) : ℂ) =
    Phase.mean N (movingPhase N).toArithmeticSequence
  rw [← mean_indicator]
  nth_rw 1 [← mean_one N hN.ne']
  unfold Phase.mean
  rw [← mul_div_assoc, ← sub_div, mul_sum, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro n hn
  obtain ⟨hn₀, hnN⟩ := mem_Icc.mp hn
  simp only [Phase.toArithmeticSequence_apply, Phase.one_eval,
    Circle.coe_one, eventIndicator, sign_eq_ite hn₀ hnN]
  split <;> norm_num [circle_one_ne_neg_one]

private def chosenPhase {k : ℕ} (N : ℕ) (s : Finset (Fin k)) (i : Fin k) : Phase :=
  if i ∈ s then movingPhase N else 1

private def signWeight (b : Bool) : ℂ := if b then -1 else 1

private def patternFactor (N : ℕ) (b : Bool) (m : ℤ) : ℂ :=
  ((1 : Phase).zeroExtend m + signWeight b * (movingPhase N).zeroExtend m) / 2

private theorem prod_expand {k : ℕ} (f g : Fin k → ℂ) :
    (∏ i, (g i + f i)) =
      ∑ s : Finset (Fin k), ∏ i, if i ∈ s then f i else g i := by
  simp_rw [add_comm (g _), Fintype.prod_add]
  apply sum_congr rfl
  intro s _
  rw [← Finset.prod_mul_prod_compl s]
  congr 1
  · exact prod_congr rfl (fun i hi ↦ (ite_eq_left hi).symm)
  · exact prod_congr rfl (fun i hi ↦ (ite_eq_right (mem_compl.mp hi)).symm)

private theorem mixed_chosen_limit {k : ℕ} (s : Finset (Fin k)) (h : Fin k → ℤ)
    (hh : Function.Injective h) :
    Tendsto (fun N ↦ Phase.mixedShiftAverage N (chosenPhase N s) h) atTop
      (𝓝 (∏ i, if i ∈ s then (1 - 2 * (Real.log 2 : ℂ)) else 1)) := by
  have hn : Tendsto (fun N : ℕ ↦ N + 1) atTop atTop := tendsto_add_atTop_nat 1
  have hrow₁ : ∀ i : Fin k, Phase.PrimeConvergence (fun j ↦ chosenPhase (j + 1) s i) := by
    intro i p hp
    by_cases hi : i ∈ s
    · simp only [chosenPhase, ite_eq_left hi]
      exact (row_properties.1 p hp).comp hn
    · simp [chosenPhase, hi]
  have hrow₂ : ∀ i : Fin k,
      Phase.BoundedPrimeDistance (fun N ↦ N + 1) (fun j ↦ chosenPhase (j + 1) s i) := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨C, hC⟩ := row_properties.2.1
      exact ⟨C, fun j ↦ by simpa [chosenPhase, movingPhase, hi] using hC (j + 1)⟩
    · exact ⟨0, fun j ↦ by simp [chosenPhase, hi, Phase.delta]⟩
  have hmix := MixedMean.mixed_mean (fun N : ℕ ↦ N + 1)
    (fun j ↦ chosenPhase (j + 1) s) h (fun j ↦ Nat.succ_pos j) hn hh hrow₁ hrow₂
  have hprod : Tendsto (fun N ↦ ∏ i, Phase.mean N (chosenPhase N s i).toArithmeticSequence)
      atTop (𝓝 (∏ i, if i ∈ s then (1 - 2 * (Real.log 2 : ℂ)) else 1)) := by
    apply tendsto_finsetProd
    intro i _
    by_cases hi : i ∈ s
    · simpa [chosenPhase, hi] using mean_moving
    · simp only [chosenPhase, ite_eq_right hi]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop 0] with N hN
      exact (mean_one N hN.ne').symm
  apply (tendsto_add_atTop_iff_nat 1).mp
  simpa only [ExcessSpec.excess, Function.comp_apply, sub_add_cancel, zero_add] using
    hmix.add (hprod.comp hn)

private theorem pattern_mean_limit {k : ℕ} (h : Fin k → ℤ) (b : Fin k → Bool)
    (hh : Function.Injective h) :
    Tendsto (fun N ↦ Phase.mean N (fun n ↦ ∏ i, patternFactor N (b i) ((n : ℤ) + h i)))
      atTop (𝓝 (∏ i, if b i then (Real.log 2 : ℂ) else 1 - (Real.log 2 : ℂ))) := by
  let c (s : Finset (Fin k)) (i : Fin k) : ℂ := if i ∈ s then signWeight (b i) else 1
  have hexpand (N : ℕ) (n : ℕ) :
      (∏ i, patternFactor N (b i) ((n : ℤ) + h i)) =
        (∑ s : Finset (Fin k), (∏ i, c s i) *
          ∏ i, (chosenPhase N s i).zeroExtend ((n : ℤ) + h i)) / (2 : ℂ) ^ k := by
    simp only [patternFactor, prod_div_distrib, prod_const, card_univ, Fintype.card_fin]
    congr 1
    rw [prod_expand]
    apply sum_congr rfl
    intro s _
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    by_cases hi : i ∈ s <;> simp [hi, c, chosenPhase]
  have hlimit :
      (∏ i, if b i then (Real.log 2 : ℂ) else 1 - (Real.log 2 : ℂ)) =
        (∑ s : Finset (Fin k), (∏ i, c s i) *
          ∏ i, if i ∈ s then (1 - 2 * (Real.log 2 : ℂ)) else 1) / (2 : ℂ) ^ k := by
    have hfactor (i : Fin k) :
        (if b i then (Real.log 2 : ℂ) else 1 - (Real.log 2 : ℂ)) =
          (1 + signWeight (b i) * (1 - 2 * (Real.log 2 : ℂ))) / 2 := by
      cases b i <;> simp [signWeight]
      ring
    simp_rw [hfactor, prod_div_distrib, prod_const, card_univ, Fintype.card_fin]
    congr 1
    rw [prod_expand]
    apply sum_congr rfl
    intro s _
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    by_cases hi : i ∈ s <;> simp [hi, c]
  rw [hlimit]
  refine ((tendsto_finsetSum Finset.univ fun s _ ↦
    tendsto_const_nhds.mul (mixed_chosen_limit s h hh)).div_const ((2 : ℂ) ^ k)).congr ?_
  intro N
  simp_rw [hexpand, Phase.mixedShiftAverage, Phase.mean, ← mul_div_assoc, ← sum_div]
  rw [sum_comm]
  simp_rw [mul_sum]
  ring


private theorem norm_zeroExtend_le (a : Phase) (m : ℤ) : ‖a.zeroExtend m‖ ≤ 1 := by
  change ‖(if 0 < m then (a m.toNat : ℂ) else 0)‖ ≤ 1
  split <;> simp

private theorem norm_patternFactor_le (N : ℕ) (b : Bool) (m : ℤ) :
    ‖patternFactor N b m‖ ≤ 1 := by
  have hsign : ‖signWeight b‖ = 1 := by cases b <;> simp [signWeight]
  rw [patternFactor, norm_div, Complex.norm_ofNat, div_le_iff₀ (by norm_num)]
  have h := norm_add_le ((1 : Phase).zeroExtend m) (signWeight b * (movingPhase N).zeroExtend m)
  rw [norm_mul, hsign, one_mul] at h
  linarith [norm_zeroExtend_le (1 : Phase) m, norm_zeroExtend_le (movingPhase N) m]

private theorem patternFactor_on_interval (N : ℕ) (b : Bool) (m : ℤ)
    (hm : 0 < m) (hmN : m ≤ N) :
    patternFactor N b m = if (hasLargePrime N m.toNat ↔ b = true) then 1 else 0 := by
  change ((if 0 < m then ((1 : Phase) m.toNat : ℂ) else 0) +
    signWeight b * (if 0 < m then (movingPhase N m.toNat : ℂ) else 0)) / 2 = _
  have hm' : 0 < m.toNat := by omega
  have hmN' : m.toNat ≤ N := by omega
  simp only [ite_eq_left hm, Phase.one_eval, Circle.coe_one, sign_eq_ite hm' hmN']
  cases b <;> by_cases h : hasLargePrime N m.toNat <;> norm_num [signWeight, h]

private theorem pattern_error {k : ℕ} (h : Fin k → ℤ) (b : Fin k → Bool)
    (E : ℕ → ℤ → Prop)
    (hE : ∀ (N : ℕ) (m : ℤ), 0 < m → m ≤ N → (E N m ↔ hasLargePrime N m.toNat)) :
    Tendsto (fun N ↦
      (prefixProbability N (fun n ↦ ∀ i, E N ((n : ℤ) + h i) ↔ b i = true) : ℂ) -
        Phase.mean N (fun n ↦ ∏ i, patternFactor N (b i) ((n : ℤ) + h i))) atTop (𝓝 0) := by
  let B := ∑ i, (h i).natAbs
  have hb (i : Fin k) : (h i).natAbs ≤ B := single_le_sum (f := fun j ↦ (h j).natAbs)
    (fun j _ ↦ Nat.zero_le _) (mem_univ i)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (show Tendsto (fun N : ℕ ↦ 2 * (2 * (B : ℝ)) / (N : ℝ)) atTop (𝓝 0) from
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_gt_atTop 0] with N hN
  let edge := Icc 1 B ∪ Icc (N + 1 - B) N
  let I (n : ℕ) : ℂ := eventIndicator (∀ i, E N ((n : ℤ) + h i) ↔ b i = true)
  let G (n : ℕ) : ℂ := ∏ i, patternFactor N (b i) ((n : ℤ) + h i)
  have hcard : edge.card ≤ 2 * B := by
    apply (card_union_le _ _).trans
    simp only [Nat.card_Icc]
    omega
  have hgood (n : ℕ) (hn : n ∈ Icc 1 N) (hout : n ∉ edge) : I n = G n := by
    have hnB : B < n := by
      have hn' := (mem_Icc.mp hn).1
      by_contra! hh
      exact hout (mem_union_left _ (mem_Icc.mpr ⟨hn', hh⟩))
    have hnNB : n + B ≤ N := by
      have hn' := (mem_Icc.mp hn).2
      by_contra! hh
      exact hout (mem_union_right _ (mem_Icc.mpr ⟨by omega, hn'⟩))
    have hr (i : Fin k) : 0 < (n : ℤ) + h i ∧ (n : ℤ) + h i ≤ N := by
      have hh := hb i
      omega
    have hp (i : Fin k) :
        patternFactor N (b i) ((n : ℤ) + h i) =
          if (E N ((n : ℤ) + h i) ↔ b i = true) then 1 else 0 := by
      rw [patternFactor_on_interval N (b i) _ (hr i).1 (hr i).2,
        hE _ _ (hr i).1 (hr i).2]
    dsimp [I, G, eventIndicator]
    simp_rw [hp]
    split <;> rename_i he
    · exact (prod_eq_one (fun i _ ↦ ite_eq_left (he i))).symm
    · obtain ⟨i, hi⟩ := not_forall.mp he
      exact (prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm
  have hnorm (n : ℕ) : ‖I n - G n‖ ≤ 2 := by
    have hI : ‖I n‖ ≤ 1 := by dsimp [I, eventIndicator]; split <;> norm_num
    have hG : ‖G n‖ ≤ 1 := by
      dsimp [G]
      calc
        _ ≤ ∏ i, ‖patternFactor N (b i) ((n : ℤ) + h i)‖ := Finset.norm_prod_le _ _
        _ ≤ ∏ i, (1 : ℝ)  := prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
          (fun _ _ ↦ norm_patternFactor_le _ _ _)
        _ = 1 := prod_const_one
    exact (norm_sub_le _ _).trans (by linarith)
  rw [sub_zero, ← mean_indicator]
  change ‖Phase.mean N I - Phase.mean N G‖ ≤ _
  rw [Phase.mean, Phase.mean, ← sub_div, norm_div, Complex.norm_natCast, ← sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ ∑ n ∈ Icc 1 N, ‖I n - G n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Icc 1 N, if n ∈ edge then (2 : ℝ) else 0 := by
      apply sum_le_sum
      intro n hn
      split <;> rename_i he
      · exact hnorm n
      · simp [hgood n hn he]
    _ ≤ 2 * (2 * (B : ℝ)) := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have he' : #((Icc 1 N).filter (· ∈ edge)) ≤ 2 * B :=
        (card_le_card (fun _ hx ↦ (mem_filter.mp hx).2)).trans hcard
      have he'' : (#((Icc 1 N).filter (· ∈ edge)) : ℝ) ≤ 2 * (B : ℝ) := by exact_mod_cast he'
      linarith

theorem shift_patterns : LargePrimeSignSpec.shiftPatterns := by
  intro k h b E hh hE
  have hc := (pattern_error h b E hE).add (pattern_mean_limit h b hh)
  have hcast : Tendsto (fun N ↦
      (prefixProbability N (fun n ↦ ∀ i, E N ((n : ℤ) + h i) ↔ b i = true) : ℂ)) atTop
      (𝓝 (∏ i, if b i then (Real.log 2 : ℂ) else 1 - (Real.log 2 : ℂ))) := by
    simpa only [sub_add_cancel, zero_add] using hc
  have hreal := Complex.continuous_re.continuousAt.tendsto.comp hcast
  have hlim : (∏ i, if b i then (Real.log 2 : ℂ) else 1 - (Real.log 2 : ℂ)) =
      ((∏ i, if b i then Real.log 2 else 1 - Real.log 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    congr 1
    funext i
    cases b i <;> simp
  rw [hlim, Complex.ofReal_re] at hreal
  exact hreal

theorem adjacent : LargePrimeSignSpec.adjacent := by
  constructor
  · let h (i : Fin 2) : ℤ := i.val
    have hh : Function.Injective h := fun i j H ↦ Fin.ext (Int.ofNat_inj.mp H)
    have ht := shift_patterns h (fun _ ↦ true) (fun N m ↦ hasLargePrime N m.toNat) hh
      (fun _ _ _ _ ↦ Iff.rfl)
    have h0 (n : ℕ) : ((n : ℤ) + h 0).toNat = n := by simp [h]
    have h1 (n : ℕ) : ((n : ℤ) + h 1).toNat = n + 1 := by
      change ((n : ℤ) + 1).toNat = n + 1
      omega
    simpa only [Fin.forall_fin_two, Fin.prod_univ_two, h0, h1, iff_true, ite_true, pow_two] using ht
  · intro N n p hp hd
    exact (mem_band.mp hp).1.not_dvd_one (by simpa using Nat.dvd_sub hd.2 hd.1)

theorem absence : LargePrimeSignSpec.absence := by
  intro k h E hh hE
  simpa using shift_patterns h (fun _ ↦ false) E hh hE

end
end ShiftLimits.Mixing.LargePrimeSign

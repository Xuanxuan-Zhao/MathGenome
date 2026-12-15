import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.DyadicPrimes
import Mathlib.NumberTheory.Bertrand
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Finset Filter Real
open LocalUniformity (primesUpTo)
open LocalUniformity.GramSpec (primeBand)
open scoped BigOperators

namespace OrdinaryV89

private theorem mem_primesUpTo {y : ℝ} (hy : 0 ≤ y) {p : ℕ} :
    p ∈ primesUpTo y ↔ p.Prime ∧ (p : ℝ) ≤ y := by
  simp only [primesUpTo, mem_filter, mem_Icc, Nat.le_floor_iff hy]
  exact ⟨fun ⟨h, hp⟩ => ⟨hp, h.2⟩, fun ⟨hp, h⟩ => ⟨⟨hp.one_lt.le, h⟩, hp⟩⟩

private theorem mem_primeBand {x : ℝ} (hx : 0 ≤ x) {p : ℕ} {left right : Bool} :
    p ∈ primeBand x left right ↔ p.Prime ∧
      (if left then x ≤ (p : ℝ) else x < (p : ℝ)) ∧
      (if right then (p : ℝ) ≤ 2 * x else (p : ℝ) < 2 * x) := by
  rw [primeBand, mem_filter, mem_primesUpTo (by positivity)]
  cases left <;> cases right <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    constructor <;> rintro ⟨h₁, h₂, h₃⟩
  all_goals first
    | exact ⟨h₁.1, h₂, h₃⟩
    | exact ⟨⟨h₁, h₃.le⟩, h₂, h₃⟩
    | exact ⟨⟨h₁, h₃⟩, h₂, h₃⟩

private theorem theta_eq_sum (y : ℝ) :
    Chebyshev.theta y = ∑ p ∈ primesUpTo y, log (p : ℝ) := by
  rw [Chebyshev.theta_eq_sum_primesLE, Nat.primesLE_eq_filter_Icc_one]
  rfl

private theorem log_centralBinom_eq_sum (n : ℕ) :
    log (n.centralBinom : ℝ) =
      ∑ p ∈ Nat.primesLE (2 * n), (n.centralBinom.factorization p : ℝ) * log (p : ℝ) := by
  rw [log_nat_eq_sum_factorization, Finsupp.sum]
  apply sum_subset
  · intro p hp
    have h := Finsupp.mem_support_iff.mp hp
    exact Nat.mem_primesLE.mpr ⟨Nat.le_two_mul_of_factorization_centralBinom_pos
      (Nat.pos_of_ne_zero h), by
        by_contra hn
        exact h (Nat.factorization_eq_zero_of_not_prime _ hn)⟩
  · intro p _ hp
    simp [Finsupp.notMem_support_iff.mp hp]

/-- Bound the logarithm by the contributions from small prime powers, first
powers below `2n/3`, and primes in the dyadic band. -/
private theorem log_centralBinom_upper {n : ℕ} (hn : 4 ≤ n) :
    log (n.centralBinom : ℝ) ≤
      √(2 * (n : ℝ)) * log (2 * (n : ℝ)) +
      Chebyshev.theta (2 * (n : ℝ) / 3) +
      ((primeBand (n : ℝ) false true).card : ℝ) * log (2 * (n : ℝ)) := by
  classical
  let a := (2 : ℝ) * n
  let s := Nat.primesLE (2 * n)
  let small := s.filter (· ≤ Nat.sqrt (2 * n))
  let low := primesUpTo (a / 3)
  let band := primeBand (n : ℝ) false true
  have ha : 1 ≤ a := by dsimp [a]; exact_mod_cast (show 1 ≤ 2 * n by omega)
  have hlow : low ⊆ s := by
    intro p hp
    obtain ⟨hpp, hpa⟩ := (mem_primesUpTo (by positivity)).mp hp
    refine Nat.mem_primesLE.mpr ⟨?_, hpp⟩
    have : (p : ℝ) ≤ 2 * (n : ℝ) := by linarith
    exact_mod_cast this
  have hband : band ⊆ s := by
    intro p hp
    obtain ⟨hpp, _, hpa⟩ := (mem_primeBand (by positivity)).mp hp
    exact Nat.mem_primesLE.mpr ⟨by exact_mod_cast hpa, hpp⟩
  have hsmall : (small.card : ℝ) ≤ √a := by
    have hsub : small ⊆ Icc 1 (Nat.sqrt (2 * n)) := by
      intro p hp
      obtain ⟨hps, hsqrt⟩ := mem_filter.mp hp
      exact mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hps).2.one_lt.le, hsqrt⟩
    have hcard := card_le_card hsub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
    exact (show (small.card : ℝ) ≤ (Nat.sqrt (2 * n) : ℝ) by exact_mod_cast hcard).trans
      (by simpa [a] using (Real.nat_sqrt_le_real_sqrt (a := 2 * n)))
  rw [log_centralBinom_eq_sum]
  calc
    _ ≤ ∑ p ∈ s,
        ((if p ∈ small then log a else 0) +
         (if p ∈ low then log (p : ℝ) else 0) +
         (if p ∈ band then log a else 0)) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hpa, hpp⟩ := Nat.mem_primesLE.mp hp
      have hlogp : 0 ≤ log (p : ℝ) := log_nonneg (by exact_mod_cast hpp.one_lt.le)
      have hloga : 0 ≤ log a := log_nonneg ha
      -- A small prime contributes at most the logarithm of the full cutoff.
      by_cases hs : p ∈ small
      · have hpow : (p : ℝ) ^ n.centralBinom.factorization p ≤ a := by
          dsimp only [a, Nat.centralBinom]
          exact_mod_cast (Nat.pow_factorization_choose_le
            (n := 2 * n) (k := n) (p := p) (by omega))
        have hh := log_le_log (pow_pos (by exact_mod_cast hpp.pos) _ : 0 < (p : ℝ) ^ n.centralBinom.factorization p) hpow
        rw [log_pow] at hh
        simp only [hs, ite_true]
        linarith only [hh, show 0 ≤ (if p ∈ low then log (p : ℝ) else 0) by positivity,
          show 0 ≤ (if p ∈ band then log a else 0) by positivity]
      · have hpBig : 2 * n < p ^ 2 := Nat.sqrt_lt'.mp <|
          (not_le.mp fun h => hs (mem_filter.mpr ⟨hp, h⟩))
        have hexp : (n.centralBinom.factorization p : ℝ) ≤ 1 := by
          exact_mod_cast (Nat.factorization_choose_le_one (k := n) hpBig)
        have hterm : (n.centralBinom.factorization p : ℝ) * log (p : ℝ) ≤ log (p : ℝ) :=
          mul_le_of_le_one_left hlogp hexp
        by_cases hl : p ∈ low
        · simp only [hs, hl, ite_false, ite_true, zero_add]
          linarith only [hterm, show 0 ≤ (if p ∈ band then log a else 0) by positivity]
        · by_cases hpn : p ≤ n
          · have hp3 : 2 * n < 3 * p := by
              have hreal : a / 3 < (p : ℝ) :=
                lt_of_not_ge fun h => hl ((mem_primesUpTo (by positivity)).mpr ⟨hpp, h⟩)
              have : 2 * (n : ℝ) < 3 * (p : ℝ) := by dsimp [a] at hreal; linarith
              exact_mod_cast this
            rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul (by omega) hpn hp3]
            simp only [Nat.cast_zero, zero_mul, hs, hl, ite_false, zero_add]
            positivity
          · have hb : p ∈ band := (mem_primeBand (by positivity)).mpr
              ⟨hpp, by exact_mod_cast (lt_of_not_ge hpn), by exact_mod_cast hpa⟩
            simpa [hs, hl, hb] using hterm.trans
              (log_le_log (by exact_mod_cast hpp.pos) (by dsimp [a]; exact_mod_cast hpa))
    _ = (small.card : ℝ) * log a + Chebyshev.theta (a / 3) +
        (band.card : ℝ) * log a := by
      rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter, ← sum_filter]
      rw [filter_mem_eq_inter, filter_mem_eq_inter, filter_mem_eq_inter,
        inter_eq_right.mpr (filter_subset _ _), inter_eq_right.mpr hlow,
        inter_eq_right.mpr hband, theta_eq_sum]
      simp [low, small]
    _ ≤ _ := by gcongr; exact log_nonneg ha

private theorem eventual_integer_band_lower :
    ∃ T : ℝ, 4 ≤ T ∧ ∀ n : ℕ, T ≤ (n : ℝ) →
      log 4 / 6 * (n : ℝ) ≤
        ((primeBand (n : ℝ) false true).card : ℝ) * log (2 * (n : ℝ)) := by
  have hl : 0 < log (4 : ℝ) := log_pos (by norm_num)
  have hsmall := (isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).bound
    (c := log 4 / 24) (by positivity)
  obtain ⟨U, hU⟩ := eventually_atTop.1 hsmall
  refine ⟨max 4 U, le_max_left _ _, fun n hn => ?_⟩
  have hn₄ : (4 : ℝ) ≤ n := (le_max_left _ _).trans hn
  have hn₁ : (1 : ℝ) ≤ n := by linarith
  have hn₀ : 0 < n := by exact_mod_cast (show (0 : ℝ) < n by linarith)
  let a := (2 : ℝ) * n
  have ha : 1 ≤ a := by dsimp [a]; linarith
  have hUa : U ≤ a := ((le_max_right _ _).trans hn).trans (by dsimp [a]; linarith)
  have hlog : log a ≤ (log 4 / 24) * √a := by
    rw [sqrt_eq_rpow]
    simpa only [Real.norm_eq_abs, abs_of_nonneg (log_nonneg ha),
      abs_of_nonneg (rpow_nonneg (by positivity : 0 ≤ a) _)] using hU a hUa
  have herr : √a * log a ≤ (log 4 / 24) * a := calc
    _ ≤ √a * ((log 4 / 24) * √a) := mul_le_mul_of_nonneg_left hlog (sqrt_nonneg a)
    _ = _ := by
      rw [show √a * ((log 4 / 24) * √a) = (log 4 / 24) * (√a * √a) by ring,
        mul_self_sqrt (by positivity)]
  -- The factor n in the central binomial lower bound costs only log n.
  have hlogn : log (n : ℝ) ≤ √a * log a := calc
    _ ≤ log a := log_le_log (by positivity) (by dsimp [a]; linarith)
    _ ≤ _ := le_mul_of_one_le_left (log_nonneg ha) (by simpa using sqrt_le_sqrt ha)
  have hbin := log_le_log
    (pow_pos (by norm_num) n : 0 < (4 : ℝ) ^ n)
    (show (4 : ℝ) ^ n ≤ (n : ℝ) * (n.centralBinom : ℝ) by
      exact_mod_cast (Nat.four_pow_lt_mul_centralBinom n (by exact_mod_cast hn₄)).le)
  rw [log_pow, log_mul (by positivity) (by exact_mod_cast n.centralBinom_ne_zero)] at hbin
  have hupper := log_centralBinom_upper (by exact_mod_cast hn₄ : 4 ≤ n)
  have htheta := Chebyshev.theta_le_log4_mul_x (show 0 ≤ a / 3 by positivity)
  change log (n.centralBinom : ℝ) ≤ √a * log a + Chebyshev.theta (a / 3) +
    ((primeBand (n : ℝ) false true).card : ℝ) * log a at hupper
  dsimp [a] at *
  linarith only [hbin, hupper, herr, hlogn, htheta]

/-- Every prime in the integer band at ⌊x⌋₊ lies strictly between
x and 2*x. The only possible upper-end equality is composite. -/
private theorem integer_band_subset {x : ℝ} (hx : 3 ≤ x) (left right : Bool) :
    primeBand (⌊x⌋₊ : ℝ) false true ⊆ primeBand x left right := by
  intro p hp
  have hx₀ : 0 ≤ x := by linarith
  obtain ⟨hpp, hL, hR⟩ := (mem_primeBand (by positivity)).mp hp
  have hxL : x < (p : ℝ) := by
    refine (Nat.lt_floor_add_one x).trans_le ?_
    exact_mod_cast (show ⌊x⌋₊ + 1 ≤ p by exact_mod_cast hL)
  have hn : 3 ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx₀).mpr (by exact_mod_cast hx)
  have hR' : p < 2 * ⌊x⌋₊ := by
    apply lt_of_le_of_ne (by exact_mod_cast hR)
    intro he
    exact Nat.not_prime_mul (by decide) (by omega : ⌊x⌋₊ ≠ 1) (he ▸ hpp)
  have hxR : (p : ℝ) < 2 * x := calc
    _ < 2 * (⌊x⌋₊ : ℝ) := by exact_mod_cast hR'
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.floor_le hx₀) (by norm_num)
  apply (mem_primeBand hx₀).mpr
  exact ⟨hpp, by cases left <;> simp [hxL, hxL.le], by cases right <;> simp [hxR, hxR.le]⟩

private theorem band_upper {x : ℝ} (hx : 3 ≤ x) (left right : Bool) :
    ((primeBand x left right).card : ℝ) ≤ (2 * log 4) * (x / log x) := by
  have hx₀ : 0 ≤ x := by linarith
  have hxlog : 0 < log x := log_pos (by linarith)
  have hb : primeBand x left right ⊆ primesUpTo (2 * x) := by
    unfold primeBand
    exact filter_subset _ _
  have hs : ∀ p ∈ primeBand x left right, log x ≤ log (p : ℝ) := by
    intro p hp
    apply log_le_log (by linarith)
    have h := ((mem_primeBand hx₀).mp hp).2.1
    cases left <;> simp_all [le_of_lt]
  have hsum : ((primeBand x left right).card : ℝ) * log x ≤ log 4 * (2 * x) := calc
    _ = ∑ _ ∈ primeBand x left right, log x := by simp
    _ ≤ ∑ p ∈ primeBand x left right, log (p : ℝ) := sum_le_sum hs
    _ ≤ Chebyshev.theta (2 * x) := by
      rw [theta_eq_sum]
      apply sum_le_sum_of_subset_of_nonneg hb
      intro p hp _
      exact log_nonneg (by exact_mod_cast ((mem_primesUpTo (by positivity)).mp hp).1.one_lt.le)
    _ ≤ _ := Chebyshev.theta_le_log4_mul_x (by positivity)
  rw [← mul_div_assoc]
  apply (le_div_iff₀ hxlog).mpr
  calc
    _ ≤ log 4 * (2 * x) := hsum
    _ = 2 * log 4 * x := by ring

theorem dyadicPrimesAllEndpoints : DyadicPrimesSpec.allEndpointsStatement := by
  obtain ⟨T, hT, hnat⟩ := eventual_integer_band_lower
  have hl : 0 < log (4 : ℝ) := log_pos (by norm_num)
  refine ⟨log 4 / 24, 2 * log 4, T + 1, by positivity, by positivity,
    by linarith, fun x hx left right => ⟨?_, band_upper (by linarith) left right⟩⟩
  let n := ⌊x⌋₊
  have hx₀ : 0 ≤ x := by linarith
  have hnT : T ≤ (n : ℝ) := by
    have h := Nat.lt_floor_add_one x
    change x < (n : ℝ) + 1 at h
    linarith
  have hnL : x / 2 ≤ (n : ℝ) := by
    have h := Nat.lt_floor_add_one x
    change x < (n : ℝ) + 1 at h
    linarith
  have hnR : (n : ℝ) ≤ x := Nat.floor_le hx₀
  have hlog : log (2 * (n : ℝ)) ≤ 2 * log x := by
    rw [← show log (x ^ (2 : ℕ)) = 2 * log x by rw [log_pow]; norm_num]
    exact log_le_log (by linarith) (by
      nlinarith [mul_nonneg hx₀ (show 0 ≤ x - 2 by linarith)])
  have hcard : ((primeBand (n : ℝ) false true).card : ℝ) ≤
      ((primeBand x left right).card : ℝ) := by
    exact_mod_cast card_le_card (integer_band_subset (by linarith : 3 ≤ x) left right)
  have hlogx : 0 < log x := log_pos (by linarith)
  have hmul : log 4 / 6 * (x / 2) ≤ ((primeBand x left right).card : ℝ) * (2 * log x) :=
    calc
      _ ≤ log 4 / 6 * (n : ℝ) := mul_le_mul_of_nonneg_left hnL (by positivity)
      _ ≤ _ := hnat n hnT
      _ ≤ ((primeBand (n : ℝ) false true).card : ℝ) * (2 * log x) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard (by positivity)
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hlogx).mpr
  linarith only [hmul]

theorem dyadicPrimesHalfOpen : DyadicPrimesSpec.halfOpenStatement := by
  obtain ⟨c, C, T, hc, hC, hT, hlarge⟩ := dyadicPrimesAllEndpoints
  let d := min c (log 3 / T)
  have hlog3 : 0 < log (3 : ℝ) := log_pos (by norm_num)
  have hTp : 0 < T := by linarith
  refine ⟨d, 2 * log 4, lt_min hc (by positivity), by positivity, fun x hx =>
    ⟨?_, band_upper hx false true⟩⟩
  have hxpos : 0 < x := by linarith
  have hlogx : 0 < log x := log_pos (by linarith)
  by_cases htx : T ≤ x
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans
      (hlarge x htx false true).1
  · have hn : 3 ≤ ⌊x⌋₊ := (Nat.le_floor_iff hxpos.le).mpr (by exact_mod_cast hx)
    obtain ⟨p, hp, hL, hR⟩ := Nat.exists_prime_lt_and_le_two_mul ⌊x⌋₊ (by omega)
    have hp' : p ∈ primeBand (⌊x⌋₊ : ℝ) false true := (mem_primeBand (by positivity)).mpr
      ⟨hp, by exact_mod_cast hL, by exact_mod_cast hR⟩
    have hcount : (1 : ℝ) ≤ ((primeBand x false true).card : ℝ) := by
      exact_mod_cast card_pos.mpr ⟨p, integer_band_subset hx false true hp'⟩
    calc
      _ ≤ (log 3 / T) * (x / log x) := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = (x / T) * (log 3 / log x) := by ring
      _ ≤ 1 := calc
        _ ≤ log 3 / log x := mul_le_of_le_one_left (by positivity)
          ((div_le_one hTp).mpr (le_of_not_ge htx))
        _ ≤ _ := (div_le_one hlogx).mpr (log_le_log (by norm_num) hx)
      _ ≤ _ := hcount

/-- The closed-interval form used by the local uniformity interfaces. -/
theorem dyadicPrimes : LocalUniformity.PrimeEstimatesSpec.dyadicPrimesStatement := by
  obtain ⟨c, C, T, hc, hC, hT, hlarge⟩ := dyadicPrimesAllEndpoints
  refine ⟨c, C, T, hc, hC, by linarith, fun x hx => ?_⟩
  have hx₀ : 0 ≤ x := by linarith
  have heq : primeBand x true true = (primesUpTo (2 * x)).filter (fun p : ℕ => x ≤ (p : ℝ)) := by
    ext p
    rw [mem_primeBand hx₀, mem_filter, mem_primesUpTo (by positivity)]
    simp only [ite_true]
    tauto
  simpa only [heq] using hlarge x hx true true

end OrdinaryV89

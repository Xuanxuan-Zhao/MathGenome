import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Ordinary
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Base
import MathGenome.Internal.ElementaryNumberTheory.P203.Ch03.MertensReciprocal
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open scoped BigOperators Nat.Prime ArithmeticFunction
open Finset Real Filter
open MeasureTheory
open LocalUniformity.OrdinarySpec

namespace LocalUniformity.Ordinary

private theorem primesUpTo_eq_primesLE (x : ℝ) :
    primesUpTo x = Nat.primesLE ⌊x⌋₊ := by
  ext p
  rw [LocalUniformity.mem_primesUpTo, Nat.mem_primesLE]
  constructor
  · rintro ⟨hp, hpx⟩
    exact ⟨(Nat.le_floor_iff ((Nat.cast_nonneg p).trans hpx)).2 hpx, hp⟩
  · rintro ⟨hpx, hp⟩
    exact ⟨hp, (Nat.le_floor_iff' hp.ne_zero).1 hpx⟩

theorem psiBound : psiBoundStatement := by
  exact ⟨log 4 + 4, by positivity, fun x hx =>
    Chebyshev.psi_le_const_mul_self (by linarith)⟩

theorem piBound : piBoundStatement := by
  refine ⟨2 * log 4 + 2, by positivity, fun x hx => ?_⟩
  have hx' : 0 < x := by linarith
  have hl : 0 < log x := log_pos (by linarith)
  have hs : log (√x) = log x / 2 := log_sqrt hx'.le
  have hsq : (√x)^2 = x := sq_sqrt hx'.le
  have hlog : log x ≤ 2 * √x := by
    have := log_le_sub_one_of_pos (sqrt_pos.2 hx')
    linarith
  have hsbound : √x ≤ 2 * (x / log x) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hl).2
    have := mul_le_mul_of_nonneg_left hlog (sqrt_nonneg x)
    nlinarith
  calc
    _ ≤ log 4 * x / log (√x) + √x := Chebyshev.pi_le_log4_mul_div (by linarith)
    _ ≤ log 4 * x / (log x / 2) + 2 * (x / log x) := by rw [← hs]; gcongr
    _ = _ := by ring

theorem weightedMertens : weightedMertensStatement := by
  obtain ⟨C, hC, h⟩ := P203.MertensWeighted.weightedPrimeSum_bound
  refine ⟨C, hC, fun x hx => ?_⟩
  simpa only [P203Specs.MertensWeighted.M, P203Specs.PrimeProduct.primes,
    primesUpTo_eq_primesLE] using h x hx

theorem reciprocalMertens : reciprocalMertensStatement := by
  obtain ⟨C, hC, h⟩ := P203.MertensWeighted.weightedPrimeSum_bound
  refine ⟨P203.MertensReciprocal.mertensConstant, 2 * C, by positivity, fun x hx => ?_⟩
  have hl : 0 < log x := log_pos (by linarith)
  have hb : |P203Specs.MertensReciprocal.R x - log (log x) -
      P203.MertensReciprocal.mertensConstant| ≤ (2 * C) / log x := by
    rw [P203.MertensReciprocal.error_identity hx h]
    calc
      _ ≤ |(P203Specs.MertensWeighted.M x - log x) / log x| +
          |∫ t in Set.Ioi x, P203.MertensReciprocal.remainder t| := abs_sub _ _
      _ ≤ C / log x + C / log x := by
        apply add_le_add
        · rw [abs_div, abs_of_pos hl]
          exact div_le_div_of_nonneg_right (h x hx) hl.le
        · exact P203.MertensReciprocal.remainder_tail_bound hx h
      _ = _ := by ring
  simpa only [P203Specs.MertensReciprocal.R, P203Specs.PrimeProduct.primes,
    primesUpTo_eq_primesLE, one_div] using hb

private theorem rpow_contOn_Icc {Z : ℝ} (r : ℝ) :
    ContinuousOn (fun t : ℝ => t ^ r) (Set.Icc (1 : ℝ) Z) := by
  intro t ht
  exact (continuousAt_rpow_const t r (Or.inl (zero_lt_one.trans_le ht.1).ne')).continuousWithinAt

/-- Partial summation with the upper bound on the Mangoldt summatory function. -/
private theorem mangoldt_partial_bound {Z v : ℝ} (hZ : 1 ≤ Z) (hv : v ≤ 1) :
    (∑ n ∈ Ioc 0 ⌊Z⌋₊, Λ n * (n : ℝ) ^ (-1 + v)) ≤
      (log 4 + 4) * (Z ^ v + (1 - v) * ∫ t in (1 : ℝ)..Z, t ^ (-1 + v)) := by
  let K := log 4 + 4
  let f : ℝ → ℝ := fun t => t ^ (-1 + v)
  have hZpos : 0 < Z := zero_lt_one.trans_le hZ
  have hderiv : ∀ t ∈ Set.Icc (1 : ℝ) Z,
      HasDerivAt f ((-1 + v) * t ^ (-1 + v - 1)) t := by
    intro t ht
    exact hasDerivAt_rpow_const (Or.inl (zero_lt_one.trans_le ht.1).ne')
  have hfi : IntegrableOn (deriv f) (Set.Icc 1 Z) := by
    apply ((continuousOn_const.mul (rpow_contOn_Icc (-1 + v - 1))).integrableOn_compact isCompact_Icc).congr
    exact (ae_restrict_mem measurableSet_Icc).mono fun t ht => (hderiv t ht).deriv.symm
  have hint : IntervalIntegrable (fun t => deriv f t * Chebyshev.psi t) volume 1 Z := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hZ]
    simpa only [Chebyshev.psi_eq_sum_Icc] using
      integrableOn_mul_sum_Icc (fun n => Λ n) (a := 1) (b := Z) zero_le_one hfi
  have hbound : (∫ t in (1 : ℝ)..Z, - (K * (1 - v) * f t)) ≤
      ∫ t in (1 : ℝ)..Z, deriv f t * Chebyshev.psi t := by
    apply intervalIntegral.integral_mono_on hZ
    · exact ((continuousOn_const.mul (rpow_contOn_Icc (-1 + v))).neg).intervalIntegrable_of_Icc hZ
    · exact hint
    intro t ht
    have ht' : 0 < t := zero_lt_one.trans_le ht.1
    have hmul : t ^ (-1 + v - 1) * t = f t := by
      rw [rpow_sub_one ht'.ne']
      simp [f, ht'.ne']
    have hpsi : Chebyshev.psi t ≤ K * t := Chebyshev.psi_le_const_mul_self ht'.le
    have hweight : 0 ≤ (1 - v) * t ^ (-1 + v - 1) := mul_nonneg (sub_nonneg.mpr hv) (by positivity)
    have hh := mul_le_mul_of_nonneg_left hpsi hweight
    rw [(hderiv t ht).deriv]
    calc
      _ = - (((1 - v) * t ^ (-1 + v - 1)) * (K * t)) := by rw [← hmul]; ring
      _ ≤ _ := by linarith
  simp only [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at hbound
  have hab := sum_mul_eq_sub_sub_integral_mul (fun n => Λ n) (f := f)
    (a := 1) (b := Z) zero_le_one hZ (fun t ht => (hderiv t ht).differentiableAt) hfi
  rw [← Chebyshev.psi_eq_sum_Icc, ← Chebyshev.psi_eq_sum_Icc, Chebyshev.psi_one,
    mul_zero, sub_zero, ← intervalIntegral.integral_of_le hZ, Nat.floor_one] at hab
  simp_rw [← Chebyshev.psi_eq_sum_Icc] at hab
  have hsum :
      (∑ n ∈ Ioc 0 ⌊Z⌋₊, Λ n * (n : ℝ) ^ (-1 + v)) =
        f Z * Chebyshev.psi Z - ∫ t in (1 : ℝ)..Z, deriv f t * Chebyshev.psi t := by
    rw [← hab]
    refine (sum_subset (Ioc_subset_Ioc_left zero_le_one) ?_).symm.trans ?_
    · intro n hn hn'
      have hn1 : n = 1 := by simp only [mem_Ioc] at hn hn'; omega
      simp [hn1]
    · exact sum_congr rfl (fun _ _ => mul_comm _ _)
  have hend : f Z * Chebyshev.psi Z ≤ K * Z ^ v := by
    calc
      _ ≤ f Z * (K * Z) :=
        mul_le_mul_of_nonneg_left (Chebyshev.psi_le_const_mul_self hZpos.le) (by dsimp [f]; positivity)
      _ = K * (f Z * Z) := by ring
      _ = _ := by
        dsimp [f]
        rw [show -1 + v = v - 1 by ring, rpow_sub_one hZpos.ne']
        simp [hZpos.ne']
  rw [hsum]
  change _ ≤ K * (Z ^ v + (1 - v) * ∫ t in (1 : ℝ)..Z, f t)
  linarith

theorem weightedMangoldt : weightedMangoldtStatement := by
  let K := log 4 + 4
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨4 * K, by positivity, fun Z v hZ hv => ?_⟩
  have hZpos : 0 < Z := zero_lt_one.trans_le hZ
  have hv' := abs_le.mp hv
  have hc : 0 ≤ 1 - v := by linarith
  have hc' : 1 - v ≤ 3 / 2 := by linarith
  let M := max 1 (Z ^ v)
  have hM : 0 ≤ M := zero_le_one.trans (le_max_left _ _)
  have hMv : Z ^ v ≤ M := le_max_right _ _
  let J := ∫ t in (1 : ℝ)..Z, t ^ (-1 + v)
  have hJlog : J ≤ M * log Z := by
    rw [show M * log Z = ∫ t in (1 : ℝ)..Z, M * t⁻¹ by
      rw [intervalIntegral.integral_const_mul, integral_inv_of_pos zero_lt_one hZpos, div_one]]
    apply intervalIntegral.integral_mono_on hZ
    · exact (rpow_contOn_Icc (-1 + v)).intervalIntegrable_of_Icc hZ
    · exact (continuousOn_const.mul (continuousOn_id.inv₀ (fun t ht => (zero_lt_one.trans_le ht.1).ne'))).intervalIntegrable_of_Icc hZ
    intro t ht
    have ht' : 0 < t := zero_lt_one.trans_le ht.1
    have htv : t ^ v ≤ M := by
      rcases le_total v 0 with hv0 | hv0
      · exact (rpow_le_one_of_one_le_of_nonpos ht.1 hv0).trans (le_max_left _ _)
      · exact (rpow_le_rpow ht'.le ht.2 hv0).trans hMv
    rw [show -1 + v = v - 1 by ring, rpow_sub_one ht'.ne', div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right htv (inv_nonneg.mpr ht'.le)
  have hlog : log 2 ≤ log (2 * Z) := log_le_log (by norm_num) (by linarith)
  have hlower : 1 / 2 ≤ log 2 := by
    have h := log_le_sub_one_of_pos (show 0 < (2 : ℝ)⁻¹ by norm_num)
    rw [log_inv] at h
    norm_num at h ⊢
    linarith
  have hlZ : log Z ≤ log (2 * Z) := log_le_log hZpos (by linarith)
  have hmain := mangoldt_partial_bound hZ (show v ≤ 1 by linarith)
  change _ ≤ K * (Z ^ v + (1 - v) * J) at hmain
  have hlogbound :
      (∑ n ∈ Ioc 0 ⌊Z⌋₊, Λ n * (n : ℝ) ^ (-1 + v)) ≤ 4 * K * M * log (2 * Z) := by
    apply hmain.trans
    calc
      _ ≤ K * (4 * M * log (2 * Z)) := by
        apply mul_le_mul_of_nonneg_left _ hK.le
        calc
          _ ≤ M + (1 - v) * (M * log Z) := add_le_add hMv (mul_le_mul_of_nonneg_left hJlog hc)
          _ ≤ _ := by
            have h1 := mul_le_mul_of_nonneg_left (show 1 ≤ 2 * log (2 * Z) by linarith) hM
            have h2 := mul_le_mul_of_nonneg_left hlZ hM
            have h3 := mul_le_mul_of_nonneg_right hc' (mul_nonneg hM (log_nonneg hZ))
            nlinarith
      _ = _ := by ring
  change _ ≤ 4 * K * M * (if v = 0 then log (2 * Z) else _)
  by_cases hv0 : v = 0
  · rw [ite_eq_left hv0]
    exact hlogbound
  rw [ite_eq_right hv0, mul_min_of_nonneg _ _ (by positivity), le_min_iff]
  refine ⟨hlogbound, hmain.trans ?_⟩
  have hJval : J = (Z ^ v - 1) / v := by
    dsimp [J]
    rw [integral_rpow (Or.inr ⟨by simpa using hv0, ?_⟩)]
    · simp [show -1 + v + 1 = v by ring]
    · rw [Set.uIcc_of_le hZ]
      simp
  have hJinv : J ≤ M * (1 / |v|) := by
    rw [hJval, mul_one_div]
    rcases lt_or_gt_of_ne hv0 with hn | hp
    · rw [abs_of_neg hn, ← neg_div_neg_eq]
      apply div_le_div_of_nonneg_right _ (by linarith)
      have hh : 0 ≤ Z ^ v := by positivity
      linarith [le_max_left (1 : ℝ) (Z ^ v)]
    · rw [abs_of_pos hp]
      exact div_le_div_of_nonneg_right (by linarith [hMv]) hp.le
  have habsv : 0 < |v| := abs_pos.mpr hv0
  have hrecip : 2 ≤ 1 / |v| := (le_div_iff₀ habsv).2 (by linarith)
  calc
    _ ≤ K * (4 * M * (1 / |v|)) := by
      apply mul_le_mul_of_nonneg_left _ hK.le
      calc
        _ ≤ M + (1 - v) * (M * (1 / |v|)) := add_le_add hMv (mul_le_mul_of_nonneg_left hJinv hc)
        _ ≤ _ := by
          have h1 := mul_le_mul_of_nonneg_left hrecip hM
          have h2 := mul_le_mul_of_nonneg_right hc' (mul_nonneg hM (by positivity : 0 ≤ 1 / |v|))
          nlinarith
    _ = _ := by ring


private theorem log_one_sub_bounds {t : ℝ} (h₁ : t ≤ 1 / 2) :
    -t - 2 * t ^ 2 ≤ log (1 - t) ∧ log (1 - t) ≤ -t := by
  have ht : 0 < 1 - t := by linarith
  constructor
  · have h := log_le_sub_one_of_pos (inv_pos.mpr ht)
    rw [log_inv] at h
    have hrewrite : (1 - t)⁻¹ - 1 = t + t ^ 2 / (1 - t) := by
      field_simp [ht.ne']
      ring
    rw [hrewrite] at h
    have hdiv : t ^ 2 / (1 - t) ≤ 2 * t ^ 2 := by
      apply (div_le_iff₀ ht).2
      have := mul_le_mul_of_nonneg_left (show 1 ≤ 2 * (1 - t) by linarith) (sq_nonneg t)
      nlinarith
    linarith
  · linarith [log_le_sub_one_of_pos ht]

theorem primeProduct : primeProductStatement := by
  obtain ⟨B, C, hC, hrec⟩ := reciprocalMertens
  let E := |B| + C / log 2
  let S : ℕ → ℝ := fun n => ((n : ℝ) ^ 2)⁻¹
  have hS : Summable S := (summable_nat_pow_inv (p := 2)).2 (by decide)
  let D := 2 * ∑' n, S n
  refine ⟨exp (-E - D), exp E, exp_pos _, exp_pos _, fun x hx => ?_⟩
  have hl : 0 < log x := log_pos (by linarith)
  have hrec' : |(∑ p ∈ primesUpTo x, (p : ℝ)⁻¹) - log (log x) - B| ≤ C / log 2 :=
    (hrec x hx).trans (div_le_div_of_nonneg_left hC (log_pos one_lt_two)
      (log_le_log zero_lt_two hx))
  let R := ∑ p ∈ primesUpTo x, (p : ℝ)⁻¹
  have hR := abs_le.mp hrec'
  change -(C / log 2) ≤ R - log (log x) - B ∧
    R - log (log x) - B ≤ C / log 2 at hR
  have hpoint : ∀ p ∈ primesUpTo x, (0 : ℝ) < 1 - (p : ℝ)⁻¹ ∧
      (0 : ℝ) ≤ (p : ℝ)⁻¹ ∧ (p : ℝ)⁻¹ ≤ 1 / 2 := by
    intro p hp
    have hp' : (2 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast ((mem_primesUpTo x p).1 hp).1.two_le
    have hinv : (p : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [← one_div]
      exact one_div_le_one_div_of_le zero_lt_two hp'
    exact ⟨by linarith, by positivity, hinv⟩
  let Q := ∏ p ∈ primesUpTo x, (1 - (p : ℝ)⁻¹)
  have hQ : 0 < Q := prod_pos fun p hp => (hpoint p hp).1
  have hlogQ : log Q = ∑ p ∈ primesUpTo x, log (1 - (p : ℝ)⁻¹) :=
    log_prod fun p hp => (hpoint p hp).1.ne'
  have hSq : (∑ p ∈ primesUpTo x, ((p : ℝ)⁻¹) ^ 2) ≤ ∑' n, S n := by
    simpa only [S, inv_pow] using hS.sum_le_tsum (primesUpTo x) (fun n _ => by dsimp [S]; positivity)
  have hlower : -R - D ≤ log Q := by
    rw [hlogQ]
    refine le_trans ?_ (sum_le_sum fun p hp => (log_one_sub_bounds (hpoint p hp).2.2).1)
    simp only [sum_sub_distrib, sum_neg_distrib, ← mul_sum]
    change -R - D ≤ -R - _
    dsimp [D]
    linarith
  have hupper : log Q ≤ -R := by
    rw [hlogQ, show -R = ∑ p ∈ primesUpTo x, -(p : ℝ)⁻¹ by simp [R]]
    exact sum_le_sum fun p hp => (log_one_sub_bounds (hpoint p hp).2.2).2
  have hlow : -E - D ≤ log Q + log (log x) := by
    dsimp [E]
    linarith [le_abs_self B, hR.2]
  have hupp : log Q + log (log x) ≤ E := by
    dsimp [E]
    linarith [neg_abs_le B, hR.1]
  change exp (-E - D) / log x ≤ Q ∧ Q ≤ exp E / log x
  rw [div_le_iff₀ hl, le_div_iff₀ hl]
  constructor
  · simpa only [exp_add, exp_log hQ, exp_log hl] using exp_le_exp.mpr hlow
  · simpa only [exp_add, exp_log hQ, exp_log hl] using exp_le_exp.mpr hupp


theorem primeTail : primeTailStatement := by
  intro a ha
  obtain ⟨K, hK, hb⟩ := weightedMangoldt
  refine ⟨2 * K / a, by positivity, fun y u hy hu hu₁ hau => ?_⟩
  dsimp only
  let f : ℕ → ℝ := fun p => if p.Prime ∧ y < (p : ℝ) then (p : ℝ) ^ (-1 - u) else 0
  let v := -(u / 2)
  have hv : v < 0 := by dsimp [v]; linarith
  have habsv : |v| = u / 2 := by rw [abs_of_neg hv]; simp [v]
  have hf : ∀ p, 0 ≤ f p := fun p => by dsimp [f]; split <;> positivity
  have hly : 0 < log y := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos hu.le h
    linarith
  have hfiniteSum (s : Finset ℕ) : (∑ p ∈ s, f p) ≤ 2 * K / a := by
    let N := s.sup id + 1
    let A := s.filter (fun p : ℕ => p.Prime ∧ y < (p : ℝ))
    have hN : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Nat.succ_pos (s.sup id))
    have hsub : A ⊆ Ioc 0 N := by
      intro p hp
      obtain ⟨hps, hpp, _⟩ := mem_filter.mp hp
      exact mem_Ioc.mpr ⟨hpp.pos, (le_sup (f := id) hps).trans (Nat.le_succ _)⟩
    have hsum : ∑ p ∈ s, f p = ∑ p ∈ A, (p : ℝ) ^ (-1 - u) := by
      simp only [A, sum_filter, f]
    have hfinite : (∑ n ∈ Ioc 0 N, Λ n * (n : ℝ) ^ (-1 + v)) ≤ K * (1 / |v|) := by
      have hh := hb (N : ℝ) v hN (by rw [habsv]; linarith)
      rw [Nat.floor_natCast, ite_eq_right hv.ne, max_eq_left (rpow_le_one_of_one_le_of_nonpos hN hv.le),
        mul_one] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hK.le)
    have hpoint : ∀ p ∈ A,
        log y * (p : ℝ) ^ (-1 - u) ≤ Λ p * (p : ℝ) ^ (-1 + v) := by
      intro p hp
      obtain ⟨_, hpp, hpy⟩ := mem_filter.mp hp
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.one_lt.le
      rw [ArithmeticFunction.vonMangoldt_apply_prime hpp]
      exact mul_le_mul (log_le_log (by linarith) hpy.le)
        (rpow_le_rpow_of_exponent_le hp1 (by dsimp [v]; linarith)) (by positivity) (log_nonneg hp1)
    have hbound : log y * (∑ p ∈ s, f p) ≤ K * (1 / |v|) := by
      rw [hsum, mul_sum]
      exact (sum_le_sum hpoint).trans
        ((sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans hfinite)
    apply (le_of_mul_le_mul_left ?_ hly)
    calc
      _ ≤ K * (1 / |v|) := hbound
      _ = (2 * K) / u := by rw [habsv]; ring
      _ = log y * ((2 * K) / (u * log y)) := by field_simp [hu.ne', hly.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) ha hau) hly.le
  exact ⟨summable_of_sum_le hf hfiniteSum, Real.tsum_le_of_sum_le hf hfiniteSum⟩

private theorem psi_error_eventually {ρ : ℝ} (hρ : 0 < ρ) (hs : PsiPowerSaving ρ) :
    ∃ X : ℝ, 3 ≤ X ∧ ∀ x : ℝ, X ≤ x → |Chebyshev.psi x - x| ≤ x / 8 := by
  obtain ⟨C, hC, h⟩ := hs
  have hC' : C + 1 ≠ 0 := by positivity
  have hε : 0 < 1 / (32 * (C + 1)) := by positivity
  have hlittle := (isLittleO_log_rpow_rpow_atTop 2 hρ).bound hε
  obtain ⟨X, hX⟩ := eventually_atTop.mp hlittle
  refine ⟨max 3 X, le_max_left _ _, fun x hx => ?_⟩
  have hx3 := (le_max_left 3 X).trans hx
  have hx' : 0 < x := by linarith
  have hlog : log (3 * x) ≤ 2 * log x := by
    rw [log_mul (by norm_num) hx'.ne']
    linarith [log_le_log (by norm_num : 0 < (3 : ℝ)) hx3]
  have hpow := hX x ((le_max_right 3 X).trans hx)
  rw [rpow_two, norm_of_nonneg (sq_nonneg _), norm_of_nonneg (by positivity)] at hpow
  have hxρ : 0 ≤ x ^ (1 - ρ) := by positivity
  calc
    _ ≤ C * x ^ (1 - ρ) * log (3 * x) ^ 2 := h x (by linarith)
    _ ≤ C * x ^ (1 - ρ) * (2 * log x) ^ 2 := by
      gcongr
      exact log_nonneg (by linarith)
    _ = (4 * C) * x ^ (1 - ρ) * log x ^ 2 := by ring
    _ ≤ (4 * C) * x ^ (1 - ρ) * ((1 / (32 * (C + 1))) * x ^ ρ) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = (C / (8 * (C + 1))) * x := by
      rw [show 4 * C * x ^ (1 - ρ) * (1 / (32 * (C + 1)) * x ^ ρ) =
        (C / (8 * (C + 1))) * (x ^ (1 - ρ) * x ^ ρ) by field_simp [hC']; ring]
      rw [← rpow_add hx', sub_add_cancel, rpow_one]
    _ ≤ x / 8 := by
      rw [show C / (8 * (C + 1)) = (C / (C + 1)) / 8 by field_simp [hC']]
      have hh : C / (C + 1) ≤ 1 := (div_le_iff₀ (by positivity)).2 (by linarith)
      nlinarith [mul_le_mul_of_nonneg_right hh hx'.le]

theorem dyadicPrimes : dyadicPrimesStatement := by
  intro ρ hρ _ hψ
  obtain ⟨X, hX, herror⟩ := psi_error_eventually hρ hψ
  obtain ⟨D, hD⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  obtain ⟨K, hK, hπ⟩ := piBound
  let P₀ := max X ((8 * max D 0) ^ 2)
  refine ⟨1 / 8, 2 * K, P₀, by positivity, by positivity, by
    exact (show 2 ≤ X by linarith).trans (le_max_left _ _), fun P hP => ?_⟩
  have hPX : X ≤ P := (le_max_left _ _).trans hP
  have hP2 : 2 ≤ P := by linarith
  have hPpos : 0 < P := by linarith
  have hl : 0 < log P := log_pos (by linarith)
  let A := (primesUpTo (2 * P)).filter (fun p : ℕ => P ≤ (p : ℝ))
  have hDsmall : D * √(2 * P) ≤ (2 * P) / 8 := by
    have hsq := sq_sqrt (show 0 ≤ 2 * P by positivity)
    have hsqle : (8 * max D 0) ^ 2 ≤ 2 * P :=
      ((le_max_right _ _).trans hP).trans (by linarith)
    have hs : 8 * max D 0 ≤ √(2 * P) := by
      nlinarith [sqrt_nonneg (2 * P), le_max_right D 0]
    have hh := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (le_max_left D 0) (by norm_num : (0 : ℝ) ≤ 8)).trans hs)
      (sqrt_nonneg (2 * P))
    nlinarith
  have hdiff : P / 4 ≤ Chebyshev.theta (2 * P) - Chebyshev.theta P := by
    have h1 := (abs_le.mp (herror P hPX)).2
    have h2 := (abs_le.mp (herror (2 * P) (by linarith))).1
    have h3 := (hD (2 * P)).trans hDsmall
    linarith [Chebyshev.theta_le_psi P]
  have ht (x : ℝ) : Chebyshev.theta x = ∑ p ∈ primesUpTo x, log (p : ℝ) := by
    rw [primesUpTo_eq_primesLE, Chebyshev.theta_eq_sum_primesLE]
  have hsub : primesUpTo P ⊆ primesUpTo (2 * P) := by
    intro p hp
    obtain ⟨hpp, hpP⟩ := (mem_primesUpTo P p).1 hp
    exact (mem_primesUpTo (2 * P) p).2 ⟨hpp, by linarith⟩
  have hsdiff : primesUpTo (2 * P) \ primesUpTo P ⊆ A := by
    intro p hp
    obtain ⟨hbig, hsmall⟩ := mem_sdiff.mp hp
    have hprime := ((mem_primesUpTo (2 * P) p).1 hbig).1
    exact mem_filter.mpr ⟨hbig, le_of_not_ge fun hpP => hsmall ((mem_primesUpTo P p).2 ⟨hprime, hpP⟩)⟩
  have hlogs : Chebyshev.theta (2 * P) - Chebyshev.theta P ≤ ∑ p ∈ A, log (p : ℝ) := by
    rw [ht, ht, ← sum_sdiff hsub (f := fun p : ℕ => log (p : ℝ)), add_sub_cancel_right]
    exact sum_le_sum_of_subset_of_nonneg hsdiff fun p hp _ => by
      have hp' := ((mem_primesUpTo (2 * P) p).1 (mem_filter.mp hp).1).1
      exact log_nonneg (by exact_mod_cast hp'.one_lt.le)
  have hlog2P : log (2 * P) ≤ 2 * log P := by
    rw [log_mul (by norm_num) hPpos.ne']
    linarith [log_le_log zero_lt_two hP2]
  have hlogs' : (∑ p ∈ A, log (p : ℝ)) ≤ (A.card : ℝ) * (2 * log P) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨hpp, hp'⟩ := (mem_primesUpTo (2 * P) p).1 (mem_filter.mp hp).1
    exact (log_le_log (by exact_mod_cast hpp.pos) hp').trans hlog2P
  change 1 / 8 * (P / log P) ≤ (A.card : ℝ) ∧ (A.card : ℝ) ≤ 2 * K * (P / log P)
  constructor
  · rw [← mul_div_assoc, div_le_iff₀ hl]
    linarith [hdiff.trans (hlogs.trans hlogs')]
  · have hcard : (A.card : ℝ) ≤ (Nat.primeCounting ⌊2 * P⌋₊ : ℝ) := by
      rw [← Nat.primesLE_card_eq_primeCounting, ← primesUpTo_eq_primesLE]
      exact_mod_cast card_filter_le (s := primesUpTo (2 * P)) (p := fun p : ℕ => P ≤ (p : ℝ))
    have hquot : (2 * P) / log (2 * P) ≤ (2 * P) / log P :=
      div_le_div_of_nonneg_left (by positivity) hl (log_le_log hPpos (by linarith))
    calc
      _ ≤ K * ((2 * P) / log (2 * P)) := hcard.trans (hπ _ (by linarith))
      _ ≤ K * ((2 * P) / log P) := mul_le_mul_of_nonneg_left hquot hK.le
      _ = _ := by ring

end LocalUniformity.Ordinary

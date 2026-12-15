import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.WindowDefs
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.PartialLog
import Mathlib.Algebra.BigOperators.Module

open scoped BigOperators

namespace OrdinaryV89

private theorem log_step_bounds {x : ℝ} (hx : 0 < x) :
    1 / (x + 1) ≤ log (x + 1) - log x ∧
      log (x + 1) - log x ≤ 1 / x := by
  have hxp : 0 < x + 1 := by positivity
  have hp := div_pos hxp hx
  have hu := Real.log_le_sub_one_of_pos hp
  have hl := Real.one_sub_inv_le_log_of_pos hp
  rw [Real.log_div hxp.ne' hx.ne'] at hu hl
  rw [inv_div] at hl
  constructor
  · calc
      1 / (x + 1) = 1 - x / (x + 1) := by field_simp; ring
      _ ≤ _ := hl
  · calc
      _ ≤ (x + 1) / x - 1 := hu
      _ = 1 / x := by field_simp; ring

private theorem harmonic_bounds {k m : ℕ} (hk : 0 < k) (hkm : k ≤ m) :
    log ((m : ℝ) + 1) - log ((k : ℝ) + 1) ≤ (∑ n ∈ Finset.Ioc k m, (1 : ℝ) / n) ∧
      (∑ n ∈ Finset.Ioc k m, (1 : ℝ) / n) ≤ log (m : ℝ) - log (k : ℝ) := by
  rw [← Finset.Ico_add_one_add_one_eq_Ioc, ← Finset.sum_Ico_add' (fun n : ℕ => (1 : ℝ) / n) k m 1]
  constructor
  · rw [← Finset.sum_Ico_sub (fun n : ℕ => log ((n : ℝ) + 1)) hkm]
    apply Finset.sum_le_sum
    intro n _
    have hnpos : 0 < (n : ℝ) + 1 := by positivity
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using (log_step_bounds hnpos).2
  · rw [← Finset.sum_Ico_sub (fun n : ℕ => log (n : ℝ)) hkm]
    apply Finset.sum_le_sum
    intro n hn
    have hnpos : 0 < (n : ℝ) := by
      exact_mod_cast hk.trans_le (Finset.mem_Ico.mp hn).1
    simpa only [Nat.cast_add, Nat.cast_one] using (log_step_bounds hnpos).1

theorem harmonic_mass_logWindow : PartialLogSpec.harmonicMassStatement := by
  intro X W hW hWX
  have hWp : 0 < W := by linarith
  have hXp : 0 < X := hWp.trans_le hWX
  have hA : 1 ≤ X / W := (one_le_div hWp).mpr hWX
  let k := ⌊X / W⌋₊
  let m := ⌊X⌋₊
  have hk : 0 < k := Nat.le_floor (by simpa using hA : (↑(1 : ℕ) : ℝ) ≤ X / W)
  have hkm : k ≤ m := Nat.floor_mono (div_le_self hXp.le (by linarith))
  have hkr : (k : ℝ) ≤ X / W := Nat.floor_le (by linarith)
  have hmr : (m : ℝ) ≤ X := Nat.floor_le hXp.le
  have hkr' : X / W < (k : ℝ) + 1 := Nat.lt_floor_add_one (X / W)
  have hmr' : X < (m : ℝ) + 1 := Nat.lt_floor_add_one X
  have hkp : 0 < (k : ℝ) := by exact_mod_cast hk
  have hgap : log ((k : ℝ) + 1) - log (k : ℝ) ≤ 1 :=
    (log_step_bounds hkp).2.trans (div_le_self zero_le_one (by exact_mod_cast hk))
  have hlog : log W = log X - log (X / W) := by
    change Real.log W = Real.log X - Real.log (X / W)
    rw [Real.log_div hXp.ne' hWp.ne']
    ring
  have h₁ := Real.log_le_log hkp hkr
  have h₂ := Real.log_le_log (hkp.trans_le (by exact_mod_cast hkm)) hmr
  have h₃ := Real.log_le_log (by linarith : 0 < X / W) hkr'.le
  have h₄ := Real.log_le_log hXp hmr'.le
  have ⟨hl, hu⟩ := harmonic_bounds hk hkm
  change |(∑ n ∈ Finset.Ioc k m, (1 : ℝ) / n) - log W| ≤ 1
  rw [abs_le, hlog]
  constructor <;> linarith

private theorem prefix_sum_nat (a : ArithmeticSequence) (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), (if j = 0 then 0 else a j)) =
      ∑ j ∈ prefixIndices (n : ℝ), a j := by
  rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos n), ite_eq_left rfl, zero_add]
  change (∑ j ∈ Finset.Ico 1 (n + 1), (if j = 0 then 0 else a j)) = _
  rw [Finset.Ico_add_one_right_eq_Icc, prefixIndices, Nat.floor_natCast,
    LocalUniformity.initialSegment]
  apply Finset.sum_congr rfl
  intro j hj
  rw [ite_eq_right (by have := (Finset.mem_Icc.mp hj).1; omega)]

private theorem weighted_sum_nat_bound (a : ArithmeticSequence) {ε C : ℝ}
    (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (ha : ∀ t : ℝ, 1 ≤ t → ‖∑ n ∈ prefixIndices t, a n‖ ≤ ε * t + C)
    {k m : ℕ} (hk : 0 < k) (hkm : k < m) :
    ‖∑ n ∈ Finset.Ioc k m, a n / (n : ℂ)‖ ≤
      ε * (∑ n ∈ Finset.Ioc k m, (1 : ℝ) / n) + 2 * ε + 3 * C := by
  let S (n : ℕ) := ∑ j ∈ prefixIndices (n : ℝ), a j
  let r (n : ℕ) := (n : ℝ)⁻¹
  have hS (n : ℕ) (hn : 0 < n) : ‖S n‖ ≤ ε * (n : ℝ) + C :=
    ha n (by exact_mod_cast hn)
  have hnorm (n : ℕ) : ‖r n‖ = r n :=
    Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
  have hend (n : ℕ) (hn : 0 < n) : ‖r n • S n‖ ≤ ε + C := by
    have hp : (0 : ℝ) < n := by exact_mod_cast hn
    have hi : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [norm_smul, hnorm]
    calc
      _ ≤ r n * (ε * n + C) := mul_le_mul_of_nonneg_left (hS n hn) (inv_nonneg.mpr hp.le)
      _ = ε + C / n := by dsimp [r]; field_simp
      _ ≤ _ := add_le_add_right (div_le_self hC hi) _
  have hstart : ‖r (k + 1) • S k‖ ≤ ε + C := by
    rw [norm_smul, hnorm]
    exact (mul_le_mul_of_nonneg_right
      (inv_anti₀ (by exact_mod_cast hk : (0 : ℝ) < k) (by exact_mod_cast Nat.le_succ k))
      (norm_nonneg (S k))).trans (by simpa only [norm_smul, hnorm] using hend k hk)
  have hr (n : ℕ) (hn : 0 < n) : 0 ≤ r n - r (n + 1) :=
    sub_nonneg.mpr (inv_anti₀ (by exact_mod_cast hn) (by exact_mod_cast Nat.le_succ n))
  have hterm (n : ℕ) (hn : 0 < n) :
      ‖(r (n + 1) - r n) • S n‖ ≤ ε * r (n + 1) + C * (r n - r (n + 1)) := by
    have hp : (0 : ℝ) < n := by exact_mod_cast hn
    have hp' : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith [hr n hn])]
    calc
      _ = (r n - r (n + 1)) * ‖S n‖ := by ring
      _ ≤ (r n - r (n + 1)) * (ε * n + C) :=
        mul_le_mul_of_nonneg_left (hS n hn) (hr n hn)
      _ = _ := by
        simp only [r, Nat.cast_add, Nat.cast_one]
        field_simp
        ring
  -- Abel summation uses a prefix indexed from zero, with the auxiliary term set to zero.
  have hparts :
      (∑ n ∈ Finset.Ioc k m, a n / (n : ℂ)) =
        r m • S m - r (k + 1) • S k -
          ∑ n ∈ Finset.Ioc k (m - 1), (r (n + 1) - r n) • S n := by
    refine Eq.trans ?_ (by
      simpa only [S, prefix_sum_nat] using
        Finset.sum_Ioc_by_parts r (fun n => if n = 0 then (0 : ℂ) else a n) hkm)
    apply Finset.sum_congr rfl
    intro n hn
    have hn0 : n ≠ 0 := by have := (Finset.mem_Ioc.mp hn).1; omega
    simp [hn0, r, Complex.real_smul, div_eq_mul_inv, mul_comm]
  have hshift : (∑ n ∈ Finset.Ioc k (m - 1), r (n + 1)) ≤
      ∑ n ∈ Finset.Ioc k m, (1 : ℝ) / n := by
    rw [← Finset.Ico_add_one_add_one_eq_Ioc,
      Finset.sum_Ico_add' r, Nat.sub_add_cancel (by omega : 1 ≤ m),
      Finset.Ico_add_one_add_one_eq_Ioc]
    simp only [← one_div, r]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn
      simp only [Finset.mem_Ioc] at *
      omega
    · intro n _ _
      positivity
  have htel : (∑ n ∈ Finset.Ioc k (m - 1), (r n - r (n + 1))) ≤ 1 := by
    rw [← Finset.Ico_add_one_add_one_eq_Ioc, Nat.sub_add_cancel (by omega : 1 ≤ m)]
    calc
      _ = -(∑ n ∈ Finset.Ico (k + 1) m, (r (n + 1) - r n)) := by
        rw [← Finset.sum_neg_distrib]
        simp only [neg_sub]
      _ = r (k + 1) - r m := by
        rw [Finset.sum_Ico_sub r (by omega : k + 1 ≤ m), neg_sub]
      _ ≤ 1 := by
        have hle : r (k + 1) ≤ 1 := inv_le_one_of_one_le₀ (by norm_cast; omega)
        have hnon : 0 ≤ r m := inv_nonneg.mpr (Nat.cast_nonneg _)
        linarith
  have hsum :
      ‖∑ n ∈ Finset.Ioc k (m - 1), (r (n + 1) - r n) • S n‖ ≤
        ε * (∑ n ∈ Finset.Ioc k m, (1 : ℝ) / n) + C := by
    calc
      _ ≤ ∑ n ∈ Finset.Ioc k (m - 1), ‖(r (n + 1) - r n) • S n‖ :=
        norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Ioc k (m - 1), (ε * r (n + 1) + C * (r n - r (n + 1))) :=
        Finset.sum_le_sum fun n hn => hterm n (by have := (Finset.mem_Ioc.mp hn).1; omega)
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        simpa using add_le_add (mul_le_mul_of_nonneg_left hshift hε)
          (mul_le_mul_of_nonneg_left htel hC)
  rw [hparts]
  have h₁ := norm_sub_le (r m • S m) (r (k + 1) • S k)
  have h₂ := norm_sub_le (r m • S m - r (k + 1) • S k)
    (∑ n ∈ Finset.Ioc k (m - 1), (r (n + 1) - r n) • S n)
  linarith [hend m (hk.trans hkm)]

theorem logWindow_weighted_sum_bound : PartialLogSpec.weightedSumBoundStatement := by
  intro a ε C hε hC ha X W hW hWX
  have hWp : 0 < W := by linarith
  have hXp : 0 < X := hWp.trans_le hWX
  let k := ⌊X / W⌋₊
  let m := ⌊X⌋₊
  have hk : 0 < k := Nat.le_floor (by simpa using (one_le_div hWp).mpr hWX :
    (↑(1 : ℕ) : ℝ) ≤ X / W)
  have hkm : k ≤ m := Nat.floor_mono (div_le_self hXp.le (by linarith))
  change ‖∑ n ∈ Finset.Ioc k m, a n / (n : ℂ)‖ ≤ _
  obtain he | hlt := hkm.eq_or_lt
  · rw [he, Finset.Ioc_self, Finset.sum_empty, norm_zero]
    exact add_nonneg (mul_nonneg hε (Real.log_nonneg (by linarith))) (by positivity)
  · have hmass : (∑ n ∈ Finset.Ioc k m, (1 : ℝ) / n) ≤ log W + 1 := by
      have := (abs_le.mp (harmonic_mass_logWindow X W hW hWX)).2
      change (∑ n ∈ Finset.Ioc k m, (1 : ℝ) / n) - log W ≤ 1 at this
      linarith
    have hb := weighted_sum_nat_bound a hε hC ha hk hlt
    linarith [mul_le_mul_of_nonneg_left hmass hε]

private theorem card_prefixIndices_nat (N : ℕ) : (prefixIndices (N : ℝ)).card = N := by
  simp [prefixIndices, LocalUniformity.initialSegment]

private theorem centered_prefix_bound {ι : Type*} (a : ι → ArithmeticSequence)
    (L : ℂ) (M δ : ℝ) (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (ha : ∀ i n, 0 < n → ‖a i n‖ ≤ M)
    (N₀ : ℕ)
    (hmean : ∀ N : ℕ, N₀ ≤ N → ∀ i, ‖prefixAverage (N : ℝ) (a i) - L‖ < δ)
    (i : ι) (t : ℝ) (ht : 1 ≤ t) :
    ‖∑ n ∈ prefixIndices t, (a i n - L)‖ ≤ δ * t + (M + ‖L‖) * N₀ := by
  let N := ⌊t⌋₊
  have hN : 0 < N := Nat.le_floor (by simpa using ht : (↑(1 : ℕ) : ℝ) ≤ t)
  have hNr : (N : ℝ) ≤ t := Nat.floor_le (by linarith)
  have heq : prefixIndices t = prefixIndices (N : ℝ) := by simp [prefixIndices, N]
  have hD : 0 ≤ M + ‖L‖ := by positivity
  rw [heq]
  by_cases hlarge : N₀ ≤ N
  · have hc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    have hcenter :
        (∑ n ∈ prefixIndices (N : ℝ), (a i n - L)) =
          (prefixAverage (N : ℝ) (a i) - L) * (N : ℂ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, card_prefixIndices_nat,
        nsmul_eq_mul, prefixAverage, Complex.ofReal_natCast, sub_mul,
        div_mul_cancel₀ _ hc, mul_comm (N : ℂ) L]
    rw [hcenter, norm_mul, Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_right (hmean N hlarge i).le (Nat.cast_nonneg N)).trans
      ((mul_le_mul_of_nonneg_left hNr hδ).trans
        (le_add_of_nonneg_right (mul_nonneg hD (Nat.cast_nonneg N₀))))
  · calc
      _ ≤ ∑ n ∈ prefixIndices (N : ℝ), ‖a i n - L‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ prefixIndices (N : ℝ), (M + ‖L‖) := by
        apply Finset.sum_le_sum
        intro n hn
        exact (norm_sub_le _ _).trans
          (add_le_add_left (ha i n ((mem_prefixIndices _ _).mp hn).1) _)
      _ = (M + ‖L‖) * N := by
        rw [Finset.sum_const, card_prefixIndices_nat, nsmul_eq_mul, mul_comm]
      _ ≤ (M + ‖L‖) * N₀ := mul_le_mul_of_nonneg_left
        (by exact_mod_cast (lt_of_not_ge hlarge).le) hD
      _ ≤ _ := le_add_of_nonneg_left (mul_nonneg hδ (by linarith))

private theorem log_average_sub_limit (a : ArithmeticSequence) (L : ℂ)
    {X W : ℝ} (hW : 1 < W) :
    logAverage X W a - L =
      ((∑ n ∈ logWindow X W, (a n - L) / (n : ℂ)) +
        L * (↑((∑ n ∈ logWindow X W, (1 : ℝ) / n) - log W) : ℂ)) / (log W : ℂ) := by
  have hlog : (log W : ℂ) ≠ 0 := by
    exact_mod_cast (Real.log_pos hW).ne'
  unfold logAverage
  rw [div_sub' hlog, Complex.ofReal_sub]
  congr 1
  rw [Complex.ofReal_sum, mul_sub, Finset.mul_sum]
  push_cast
  simp only [sub_div, Finset.sum_sub_distrib, mul_one_div]
  ring

theorem uniform_log_limit_of_prefix : PartialLogSpec.uniformLogLimitStatement := by
  classical
  intro ι a L M hM ha hmean ε hε
  let δ := ε / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨N₀, hN₀⟩ := hmean δ hδ
  let C : ℝ := (M + ‖L‖) * N₀
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let E : ℝ := 3 * (δ + C) + ‖L‖ + M
  let W₀ : ℝ := max 2 (Real.exp ((E + 1) / δ))
  refine ⟨W₀, le_max_left _ _, ?_⟩
  intro X W hW₀ hWX i
  have hW : 2 ≤ W := (le_max_left _ _).trans hW₀
  have hW' : 1 < W := by linarith
  have hlog := Real.log_pos hW'
  have hlarge : (E + 1) / δ ≤ log W := by
    have hl := Real.log_le_log (Real.exp_pos ((E + 1) / δ)) ((le_max_right _ _).trans hW₀)
    rwa [Real.log_exp] at hl
  have herr : E + 1 ≤ δ * log W := by
    have h := (div_le_iff₀ hδ).mp hlarge
    linarith
  have hnum : ‖logAverage X W (a i) - L‖ ≤
      (δ * log W + 3 * (δ + C) + ‖L‖) / log W := by
    rw [log_average_sub_limit _ _ hW', norm_div, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hlog]
    apply div_le_div_of_nonneg_right _ hlog.le
    have hb := logWindow_weighted_sum_bound (fun n => a i n - L) δ C hδ.le hC
      (centered_prefix_bound a L M δ hM hδ.le ha N₀ hN₀ i) X W hW hWX
    have hm := harmonic_mass_logWindow X W hW hWX
    refine (norm_add_le _ _).trans (add_le_add hb ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hm (norm_nonneg L)
  have hcomp := logAverage_endpoint_bound X W (a i) M hM (ha i) hW'
  have htriangle := norm_add_le
    (LocalUniformity.logAverage X W (a i) - logAverage X W (a i))
    (logAverage X W (a i) - L)
  rw [sub_add_sub_cancel] at htriangle
  constructor
  · exact hnum.trans_lt ((div_lt_iff₀ hlog).mpr (by
      dsimp [E, δ] at herr ⊢
      linarith))
  · apply (htriangle.trans (add_le_add hcomp hnum)).trans_lt
    rw [← add_div, div_lt_iff₀ hlog]
    dsimp [E, δ] at herr ⊢
    linarith

end OrdinaryV89

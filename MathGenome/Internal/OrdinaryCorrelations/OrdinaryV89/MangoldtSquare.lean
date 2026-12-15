import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.MangoldtSquare
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.OrdinaryPrimeEstimates
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.OrdinarySquare
import Mathlib.Analysis.Complex.ExponentialBounds

open scoped BigOperators

namespace OrdinaryV89.MangoldtSquare

open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
open LocalUniformity (initialSegment)

/-- For large radii the logarithmic row lies in the closed short interval
from the ordinary prime estimates. -/
private theorem abs_sub_le_of_log_window {m n T : ℝ}
    (hm : 0 < m) (hn : 0 < n) (hT : 8 ≤ T)
    (h : |Real.log (n / m)| ≤ 2 / T) : |n - m| ≤ 4 * m / T := by
  have hTpos : 0 < T := by linarith
  have hlog₁ := Real.log_le_sub_one_of_pos (div_pos hn hm)
  have hlog₂ := Real.log_le_sub_one_of_pos (div_pos hm hn)
  rw [← inv_div n m, Real.log_inv, inv_div] at hlog₂
  obtain ⟨hl, hu⟩ := abs_le.mp h
  have hlo : 1 - 2 / T ≤ n / m := by linarith
  have hhi : 1 - 2 / T ≤ m / n := by linarith
  have hleft := (le_div_iff₀ hm).mp hlo
  have hright := (le_div_iff₀ hn).mp hhi
  have hlower : m - n ≤ 2 * m / T := by
    linarith only [hleft, show (1 - 2 / T) * m = m - 2 * m / T by ring]
  have hright' : (n - m) * (T - 2) ≤ 2 * m := by
    have hmul := mul_le_mul_of_nonneg_right hright hTpos.le
    rw [show (1 - 2 / T) * n * T = n * (T - 2) by
      field_simp] at hmul
    linarith only [hmul]
  have hupper : n - m ≤ 4 * m / T := by
    by_contra! hbad
    have hbad' := mul_lt_mul_of_pos_right hbad (show 0 < T - 2 by linarith)
    have hscale : 2 * m ≤ (4 * m / T) * (T - 2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hTpos]
      nlinarith [mul_nonneg hm.le (show 0 ≤ T - 4 by linarith)]
    exact (not_lt_of_ge hright') (hscale.trans_lt hbad')
  have hwide : 2 * m / T ≤ 4 * m / T :=
    div_le_div_of_nonneg_right (by linarith) hTpos.le
  exact abs_le.mpr ⟨by linarith only [hlower.trans hwide], hupper⟩

private theorem mangoldtRowBound :
    ∃ K : ℝ, 0 < K ∧ ∀ (s : Finset ℕ) (m T : ℝ),
      1 ≤ m → 1 ≤ T → T ^ (2 / rho0) ≤ m →
      (∀ n ∈ s, 0 < n ∧ |Real.log ((n : ℝ) / m)| ≤ 2 / T) →
      T * (∑ n ∈ s, vonMangoldt n) ≤ K * m := by
  have hprime := OrdinaryPrimeEstimates.ordinaryPrimeEstimates
  obtain ⟨B, hB, hpsi⟩ := hprime.1
  obtain ⟨A, hA, hshort⟩ := hprime.2.2.2.2
  refine ⟨max A (64 * B), lt_of_lt_of_le hA (le_max_left _ _), ?_⟩
  intro s m T hm hT hcut hs
  have hmpos : 0 < m := by linarith
  have hTpos : 0 < T := by linarith
  by_cases hlarge : 8 ≤ T
  · have hsub : s ⊆ (Finset.Ioc 0 ⌊m + 4 * m / T⌋₊).filter
        (fun n : ℕ => |(n : ℝ) - m| ≤ 4 * m / T) := by
      intro n hn
      obtain ⟨hnpos, hlog⟩ := hs n hn
      have hnreal : 0 < (n : ℝ) := by exact_mod_cast hnpos
      have hgap := abs_sub_le_of_log_window hmpos hnreal hlarge hlog
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hnpos,
        (Nat.le_floor_iff (by positivity)).mpr ?_⟩, hgap⟩
      linarith only [(abs_le.mp hgap).2]
    have hrow := (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => vonMangoldt_nonneg)).trans (hshort T m hlarge hcut)
    calc
      _ ≤ T * (A * (m / T)) := mul_le_mul_of_nonneg_left hrow hTpos.le
      _ = A * m := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hmpos.le
  · have hexp : Real.exp 2 ≤ 8 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    have hsub : s ⊆ Finset.Ioc 0 ⌊8 * m⌋₊ := by
      intro n hn
      obtain ⟨hnpos, hlog⟩ := hs n hn
      have hnreal : 0 < (n : ℝ) := by exact_mod_cast hnpos
      have hlog' : Real.log ((n : ℝ) / m) ≤ 2 :=
        (le_abs_self _).trans (hlog.trans ((div_le_iff₀ hTpos).mpr (by linarith)))
      have hratio := (Real.log_le_iff_le_exp (div_pos hnreal hmpos)).mp hlog'
      exact Finset.mem_Ioc.mpr ⟨hnpos, (Nat.le_floor_iff (by positivity)).mpr
        ((div_le_iff₀ hmpos).mp (hratio.trans hexp))⟩
    have hrow : (∑ n ∈ s, vonMangoldt n) ≤ B * (8 * m) :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun _ _ _ => vonMangoldt_nonneg)).trans (hpsi (8 * m) (by linarith))
    calc
      _ ≤ T * (B * (8 * m)) := mul_le_mul_of_nonneg_left hrow hTpos.le
      _ ≤ 8 * (B * (8 * m)) :=
        mul_le_mul_of_nonneg_right (le_of_not_ge hlarge) (by positivity)
      _ = (64 * B) * m := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hmpos.le

theorem mangoldtMeanSquare : MangoldtSquareSpec.mangoldtMeanSquareStatement := by
  obtain ⟨K, hK, hrow⟩ := mangoldtRowBound
  obtain ⟨C, hC, hmean⟩ := LocalUniformity.OrdinarySquare.weightedMeanSquare
  refine ⟨C * K, mul_pos hC hK, ?_⟩
  intro a u T M hT
  dsimp only
  let s := (initialSegment ⌊M⌋₊).filter (fun n : ℕ => T ^ (2 / rho0) ≤ (n : ℝ))
  have hpos (n : ℕ) (hn : n ∈ s) : 0 < n :=
    (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
  refine (hmean s a vonMangoldt u T hpos (fun _ _ => vonMangoldt_nonneg) hT).trans ?_
  rw [mul_assoc C, mul_assoc C]
  apply mul_le_mul_of_nonneg_left _ hC.le
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro m hm
  have hm₁ : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hpos m hm
  let row := s.filter (fun n : ℕ => |Real.log ((n : ℝ) / (m : ℝ))| ≤ 2 / T)
  have hmass := hrow row m T hm₁ hT (Finset.mem_filter.mp hm).2 (fun n hn =>
    ⟨hpos n (Finset.mem_filter.mp hn).1, (Finset.mem_filter.mp hn).2⟩)
  calc
    _ = (‖a m‖ ^ 2 * vonMangoldt m) * (T * ∑ n ∈ row, vonMangoldt n) := by
      dsimp only [row]
      ring
    _ ≤ (‖a m‖ ^ 2 * vonMangoldt m) * (K * m) :=
      mul_le_mul_of_nonneg_left hmass (mul_nonneg (sq_nonneg _) vonMangoldt_nonneg)
    _ = _ := by ring

end OrdinaryV89.MangoldtSquare

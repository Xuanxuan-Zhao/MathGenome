import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Gmean
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.OrdinarySquare

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.PrimeEstimates
open MeasureTheory Set
open scoped BigOperators

namespace LocalUniformity.Gmean

open GmeanSpec
open ArithmeticFunction (vonMangoldt)

theorem ordinaryMeanSquare_conditional : ordinaryMeanSquareStatement :=
  OrdinarySquare.ordinaryMeanSquare

theorem weightedRow_conditional : weightedRowStatement :=
  OrdinarySquare.weightedMeanSquare

/-- Absorb the squared logarithm using half of the power saving. -/
private theorem psi_error {ρ : ℝ} (hρ : 0 < ρ) (hψ : OrdinarySpec.PsiPowerSaving ρ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x : ℝ, 2 ≤ x →
      |Chebyshev.psi x - x| ≤ A * x ^ (1 - ρ / 2) := by
  obtain ⟨C, hC, hCψ⟩ := hψ
  let ε := ρ / 4
  let D := (3 : ℝ) ^ ε / ε
  have hε : 0 < ε := by dsimp [ε]; positivity
  refine ⟨C * D ^ 2, mul_nonneg hC (sq_nonneg _), ?_⟩
  intro x hx
  have hx₀ : 0 < x := by linarith
  have hlog : Real.log (3 * x) ≤ D * x ^ ε := by
    calc
      _ ≤ (3 * x) ^ ε / ε := Real.log_le_rpow_div (by positivity) hε
      _ = _ := by rw [Real.mul_rpow (by norm_num) hx₀.le]; dsimp [D]; ring
  have hlog₀ : 0 ≤ Real.log (3 * x) := Real.log_nonneg (by linarith)
  have hsquare : (x ^ ε) ^ (2 : ℕ) = x ^ (ρ / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx₀.le]
    congr 1
    dsimp [ε]
    ring
  calc
    _ ≤ C * x ^ (1 - ρ) * Real.log (3 * x) ^ 2 := hCψ x hx
    _ ≤ C * x ^ (1 - ρ) * (D * x ^ ε) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog₀ hlog _) (by positivity)
    _ = _ := by
      rw [mul_pow, hsquare]
      calc
        _ = (C * D ^ 2) * (x ^ (1 - ρ) * x ^ (ρ / 2)) := by ring
        _ = _ := by rw [← Real.rpow_add hx₀]; congr 2; ring

/-- A row with positive indices can be bounded by the Mangoldt mass of
any real interval containing it. Use an open lower endpoint for subtraction. -/
private theorem row_le_psi_sub (s : Finset ℕ) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hs : ∀ n ∈ s, x < (n : ℝ) ∧ (n : ℝ) ≤ y) :
    ∑ n ∈ s, vonMangoldt n ≤ Chebyshev.psi y - Chebyshev.psi x := by
  have hsub : s ⊆ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊ := by
    intro n hn
    obtain ⟨hl, hu⟩ := hs n hn
    exact Finset.mem_Ioc.mpr ⟨(Nat.floor_lt hx).mpr hl,
      (Nat.le_floor_iff (hx.trans hxy)).mpr hu⟩
  have hsum := Finset.sum_Ioc_consecutive (fun n => vonMangoldt n)
    (Nat.zero_le ⌊x⌋₊) (Nat.floor_mono hxy)
  change Chebyshev.psi x + (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, vonMangoldt n) =
    Chebyshev.psi y at hsum
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)).trans_eq (eq_sub_of_add_eq' hsum)

private theorem row_le_psi (s : Finset ℕ) {y : ℝ} (hy : 0 ≤ y)
    (hs : ∀ n ∈ s, 0 < n ∧ (n : ℝ) ≤ y) :
    ∑ n ∈ s, vonMangoldt n ≤ Chebyshev.psi y := by
  rw [← sub_zero (Chebyshev.psi y), ← Chebyshev.psi_zero]
  exact row_le_psi_sub s le_rfl hy fun n hn => ⟨by exact_mod_cast (hs n hn).1, (hs n hn).2⟩

private theorem log_window {m n r : ℝ}
    (hm : 0 < m) (hn : 0 < n) (hr : 0 < r) (hr' : r ≤ 1 / 2)
    (h : |Real.log (n / m)| ≤ r) :
    m * (1 - r) ≤ n ∧ n ≤ m * (1 + 2 * r) := by
  have h₁ := Real.log_le_sub_one_of_pos (div_pos hn hm)
  have h₂ := Real.log_le_sub_one_of_pos (div_pos hm hn)
  rw [show m / n = (n / m)⁻¹ from (inv_div n m).symm, Real.log_inv, inv_div] at h₂
  obtain ⟨hl, hu⟩ := abs_le.mp h
  have hlo : 1 - r ≤ n / m := by linarith
  have hhi : 1 - r ≤ m / n := by linarith
  have hprod : 1 ≤ (1 - r) * (1 + 2 * r) := by
    nlinarith [mul_nonneg hr.le (show 0 ≤ 1 - 2 * r by linarith)]
  have hnm : n * (1 - r) ≤ m := by
    simpa [mul_comm] using (le_div_iff₀ hn).mp hhi
  constructor
  · simpa [mul_comm] using (le_div_iff₀ hm).mp hlo
  · apply le_of_mul_le_mul_left _ (show 0 < 1 - r by linarith)
    calc
      (1 - r) * n ≤ m := by simpa [mul_comm] using hnm
      _ ≤ m * ((1 - r) * (1 + 2 * r)) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hprod hm.le
      _ = _ := by ring

/-- The total Mangoldt weight within logarithmic distance (2/T) is
bounded by a constant times (m/T) above the power cutoff. -/
private theorem mangoldt_row {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 16)
    (hψ : OrdinarySpec.PsiPowerSaving ρ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (s : Finset ℕ) (m T : ℝ),
      1 ≤ T → T ^ (2 / ρ) ≤ m →
      (∀ n ∈ s, 0 < n ∧ |Real.log ((n : ℝ) / m)| ≤ 2 / T) →
      T * (∑ n ∈ s, vonMangoldt n) ≤ K * m := by
  obtain ⟨A, hA, herror⟩ := psi_error hρ hψ
  let B := Real.log 4 + 4
  have hB : 0 < B := by dsimp [B]; linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
  refine ⟨7 + 4 * A + 8 * B * Real.exp 2, by positivity, ?_⟩
  intro s m T hT hm hs
  have hT₀ : 0 < T := by linarith
  have hTm : T ≤ m := by
    calc
      T = T ^ (1 : ℝ) := (Real.rpow_one T).symm
      _ ≤ T ^ (2 / ρ) := Real.rpow_le_rpow_of_exponent_le hT
        ((le_div_iff₀ hρ).mpr (by linarith))
      _ ≤ m := hm
  have hm₀ : 0 < m := hT₀.trans_le hTm
  by_cases hlarge : 8 ≤ T
  · let x := m * (1 - 3 / T)
    let y := m * (1 + 4 / T)
    have hr : 0 < 2 / T := by positivity
    have hr' : 2 / T ≤ 1 / 2 := (div_le_iff₀ hT₀).mpr (by linarith)
    have hx : 2 ≤ x := by
      have hhalf : 1 / 2 ≤ 1 - 3 / T := by
        linarith [(div_le_iff₀ hT₀).mpr (show 3 ≤ (1 / 2) * T by linarith)]
      calc
        2 ≤ m * (1 / 2) := by linarith
        _ ≤ x := mul_le_mul_of_nonneg_left hhalf hm₀.le
    have hx' : x ≤ m := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (sub_le_self 1 (by positivity : 0 ≤ 3 / T)) hm₀.le
    have hy : m ≤ y := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (a := (1 : ℝ)) (by positivity : 0 ≤ 4 / T)) hm₀.le
    have hy' : y ≤ 2 * m := by
      rw [mul_comm 2 m]
      exact mul_le_mul_of_nonneg_left (by
        linarith [(div_le_iff₀ hT₀).mpr (show 4 ≤ 1 * T by linarith)]) hm₀.le
    have hrow := row_le_psi_sub s (by linarith) (hx'.trans hy) (fun n hn => by
      obtain ⟨hn₀, hgap⟩ := hs n hn
      have hnr : 0 < (n : ℝ) := by exact_mod_cast hn₀
      obtain ⟨hl, hu⟩ := log_window hm₀ hnr hr hr' hgap
      refine ⟨lt_of_lt_of_le (mul_lt_mul_of_pos_left ?_ hm₀) hl, ?_⟩
      · have hdiv := div_lt_div_of_pos_right (show (2 : ℝ) < 3 by norm_num) hT₀
        linarith
      · convert hu using 2
        ring)
    have hpow : T ≤ m ^ (ρ / 2) := by
      have hp := Real.rpow_le_rpow (Real.rpow_nonneg hT₀.le _) hm (by linarith : 0 ≤ ρ / 2)
      rw [← Real.rpow_mul hT₀.le, show (2 / ρ) * (ρ / 2) = 1 by field_simp, Real.rpow_one] at hp
      exact hp
    have hscale : T * m ^ (1 - ρ / 2) ≤ m := by
      calc
        _ ≤ m ^ (ρ / 2) * m ^ (1 - ρ / 2) :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
        _ = m := by rw [← Real.rpow_add hm₀, show ρ / 2 + (1 - ρ / 2) = 1 by ring, Real.rpow_one]
    have herr {z : ℝ} (hz : 2 ≤ z) (hz' : z ≤ 2 * m) :
        |Chebyshev.psi z - z| ≤ A * (2 * m ^ (1 - ρ / 2)) := by
      refine (herror z hz).trans (mul_le_mul_of_nonneg_left ?_ hA)
      calc
        _ ≤ (2 * m) ^ (1 - ρ / 2) :=
          Real.rpow_le_rpow (by linarith) hz' (by linarith)
        _ ≤ _ := by
          rw [Real.mul_rpow (by norm_num) hm₀.le]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_self_of_one_le (by norm_num) (by linarith)) (by positivity)
    have hdiff : y - x = 7 * m / T := by dsimp [x, y]; ring
    have hrow' : (∑ n ∈ s, vonMangoldt n) ≤ 7 * m / T + 4 * A * m ^ (1 - ρ / 2) := by
      linarith [hrow, le_abs_self (Chebyshev.psi y - y), neg_le_abs (Chebyshev.psi x - x),
        herr (hx.trans (hx'.trans hy)) hy', herr hx (hx'.trans (by linarith))]
    calc
      _ ≤ T * (7 * m / T + 4 * A * m ^ (1 - ρ / 2)) :=
        mul_le_mul_of_nonneg_left hrow' hT₀.le
      _ = 7 * m + 4 * A * (T * m ^ (1 - ρ / 2)) := by
        rw [mul_add, mul_comm T (7 * m / T), div_mul_cancel₀ _ hT₀.ne']
        ring
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_left hscale (show 0 ≤ 4 * A by positivity)
        have he : 0 ≤ 8 * B * Real.exp 2 * m := by positivity
        linarith
  · let y := Real.exp 2 * m
    have hy : 0 ≤ y := by dsimp [y]; positivity
    have hrow := row_le_psi s hy (fun n hn => by
      obtain ⟨hn₀, hgap⟩ := hs n hn
      have hn' : 0 < (n : ℝ) := by exact_mod_cast hn₀
      have hg : Real.log ((n : ℝ) / m) ≤ 2 :=
        (le_abs_self _).trans (hgap.trans ((div_le_iff₀ hT₀).mpr (by linarith)))
      have hexp := (Real.log_le_iff_le_exp (div_pos hn' hm₀)).mp hg
      exact ⟨hn₀, (div_le_iff₀ hm₀).mp hexp⟩)
    calc
      _ ≤ T * (B * y) := mul_le_mul_of_nonneg_left
        (hrow.trans (Chebyshev.psi_le_const_mul_self hy)) hT₀.le
      _ ≤ 8 * (B * y) := mul_le_mul_of_nonneg_right (le_of_not_ge hlarge) (by positivity)
      _ ≤ _ := by
        dsimp [y]
        have hh : 0 ≤ (7 + 4 * A) * m := by positivity
        linarith

theorem mangoldtMeanSquare_conditional (hψ : PrimeEstimatesSpec.psiPowerSavingStatement) :
    mangoldtMeanSquareStatement := by
  intro Δ hΔ hΔ'
  let ρ := WidthSpec.rho0 Δ
  have hρ : 0 < ρ := lt_min (by positivity) (by norm_num)
  have hρ' : ρ ≤ 1 / 16 := min_le_right _ _
  obtain ⟨K, hK, hrow⟩ := mangoldt_row hρ hρ' (hψ Δ hΔ hΔ')
  obtain ⟨C, hC, hmean⟩ := OrdinarySquare.weightedMeanSquare
  refine ⟨C * K, by positivity, ?_⟩
  intro a u T M hT
  dsimp only
  let s := (initialSegment ⌊M⌋₊).filter
    (fun n : ℕ => T ^ (2 / WidthSpec.rho0 Δ) ≤ (n : ℝ))
  have hpos (n : ℕ) (hn : n ∈ s) : 0 < n :=
    (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
  refine (hmean s a (fun n => vonMangoldt n) u T hpos
    (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg) hT).trans ?_
  rw [mul_assoc C, mul_assoc C]
  apply mul_le_mul_of_nonneg_left _ hC.le
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro m hm
  have hmass := hrow (s.filter (fun n : ℕ => |Real.log ((n : ℝ) / (m : ℝ))| ≤ 2 / T))
    m T hT (Finset.mem_filter.mp hm).2 (fun n hn =>
      ⟨hpos n (Finset.mem_filter.mp hn).1, (Finset.mem_filter.mp hn).2⟩)
  calc
    _ = (‖a m‖ ^ 2 * vonMangoldt m) *
          (T * ∑ n ∈ s.filter (fun n : ℕ => |Real.log ((n : ℝ) / (m : ℝ))| ≤ 2 / T),
            vonMangoldt n) := by ring
    _ ≤ (‖a m‖ ^ 2 * vonMangoldt m) * (K * m) := mul_le_mul_of_nonneg_left hmass
      (mul_nonneg (sq_nonneg _) ArithmeticFunction.vonMangoldt_nonneg)
    _ = _ := by ring

end LocalUniformity.Gmean

theorem _root_.«LocalUniformity».«Gmean».«mangoldtMeanSquare» : _root_.«LocalUniformity».«GmeanSpec».«mangoldtMeanSquareStatement» :=
  @_root_.«LocalUniformity».«Gmean».«mangoldtMeanSquare_conditional» (@_root_.«LocalUniformity».«PrimeEstimates».«psiPowerSaving»)
theorem _root_.«LocalUniformity».«Gmean».«ordinaryMeanSquare» : _root_.«LocalUniformity».«GmeanSpec».«ordinaryMeanSquareStatement» :=
  @_root_.«LocalUniformity».«Gmean».«ordinaryMeanSquare_conditional»
theorem _root_.«LocalUniformity».«Gmean».«weightedRow» : _root_.«LocalUniformity».«GmeanSpec».«weightedRowStatement» :=
  @_root_.«LocalUniformity».«Gmean».«weightedRow_conditional»

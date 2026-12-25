import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A07_Recurrence
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_04_Estimate
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace JointGeometry

private theorem initial_growth (e : ℕ) :
    homogeneousDegreeBound e 0 ^ 3 ≤ homogeneousDegreeBound e 1 ^ 2 := by
  rw [homogeneousDegreeBound_negOne, homogeneousDegreeBound_zero]
  have h : (2 * (e : ℝ)) ^ 3 ≤ ((e : ℝ) ^ 2 + 2 * e) ^ 2 := by
    nlinarith only [mul_nonneg (sq_nonneg (e : ℝ)) (sq_nonneg ((e : ℝ) - 2))]
  exact_mod_cast h

private theorem cube_le_choose_two_sq {a : ℕ} (ha : 8 ≤ a) :
    a ^ 3 ≤ (a.choose 2) ^ 2 := by
  have ha' : (8 : ℝ) ≤ a := by exact_mod_cast ha
  have hfactor : 4 * (a : ℝ) ≤ ((a : ℝ) - 1) ^ 2 := by
    nlinarith only [ha', sq_nonneg ((a : ℝ) - 8)]
  have h : (a : ℝ) ^ 3 ≤ (a.choose 2 : ℝ) ^ 2 := by
    rw [Nat.cast_choose_two]
    nlinarith only [mul_nonneg (sq_nonneg (a : ℝ)) (sub_nonneg.mpr hfactor)]
  exact_mod_cast h

private theorem eight_le_bound (e : ℕ) (he : 2 ≤ e) (r : ℕ) :
    8 ≤ homogeneousDegreeBound e (r + 1) := by
  induction r with
  | zero =>
    rw [homogeneousDegreeBound_zero]
    have hsq : 2 ^ 2 ≤ e ^ 2 := Nat.pow_le_pow_left he 2
    omega
  | succ r ih =>
    rw [homogeneousDegreeBound_step e (r + 1) (by omega)]
    have hchoose : 8 ≤ (homogeneousDegreeBound e (r + 1)).choose 2 :=
      (by decide : 8 ≤ (8 : ℕ).choose 2).trans (Nat.choose_le_choose 2 ih)
    omega

theorem homogeneousDegreeBound_growth (e : ℕ) (he : 2 ≤ e) (r : ℕ) :
    homogeneousDegreeBound e r ^ 3 ≤ homogeneousDegreeBound e (r + 1) ^ 2 := by
  cases r with
  | zero => exact initial_growth e
  | succ r =>
    have hchoose : (homogeneousDegreeBound e (r + 1)).choose 2 ≤
        homogeneousDegreeBound e (r + 1 + 1) := by
      rw [homogeneousDegreeBound_step e (r + 1) (by omega)]
      omega
    exact (cube_le_choose_two_sq (eight_le_bound e he r)).trans
      (Nat.pow_le_pow_left hchoose 2)

private theorem one_le_bound (e : ℕ) (he : 2 ≤ e) (i : ℕ) :
    1 ≤ homogeneousDegreeBound e i := by
  cases i with
  | zero => rw [homogeneousDegreeBound_negOne]; omega
  | succ i => exact (by decide : 1 ≤ 8).trans (eight_le_bound e he i)

-- After d + 1 steps, the square controls the power d + 3 of the starting value.
private theorem bound_pow_le_sq_later (e : ℕ) (he : 2 ≤ e) (i d : ℕ) :
    homogeneousDegreeBound e i ^ (d + 3) ≤
      homogeneousDegreeBound e (i + d + 1) ^ 2 := by
  induction d with
  | zero => simpa only [Nat.add_zero] using homogeneousDegreeBound_growth e he i
  | succ d ih =>
    have hpow : (homogeneousDegreeBound e i ^ (d + 1 + 3)) ^ 2 ≤
        (homogeneousDegreeBound e (i + d + 1 + 1) ^ 2) ^ 2 := calc
      (homogeneousDegreeBound e i ^ (d + 1 + 3)) ^ 2 ≤ (homogeneousDegreeBound e i ^ (d + 3)) ^ 3 := by
        rw [← pow_mul, ← pow_mul]
        exact pow_le_pow_right₀ (one_le_bound e he i) (by omega)
      _ ≤ (homogeneousDegreeBound e (i + d + 1) ^ 2) ^ 3 :=
        Nat.pow_le_pow_left ih 3
      _ = (homogeneousDegreeBound e (i + d + 1) ^ 3) ^ 2 := by
        rw [← pow_mul, ← pow_mul]
      _ ≤ _ := Nat.pow_le_pow_left (homogeneousDegreeBound_growth e he (i + d + 1)) 2
    exact le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (Nat.zero_le _) hpow

private theorem reciprocal_factorial_step (k : ℕ) (hk : 4 ≤ k) :
    (1 : ℝ) / (k.factorial : ℝ) ≤
      (5 / 4) * (1 / (k.factorial : ℝ) - 1 / ((k + 1).factorial : ℝ)) := by
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hs : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hinv : (1 : ℝ) / (((k : ℝ) + 1) * k.factorial) ≤ (1 / k.factorial) / 5 := by
    rw [div_div]
    exact one_div_le_one_div_of_le (by positivity) (by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hk') hfac.le])
  linarith only [hinv]

private theorem reciprocal_factorial_sum (n : ℕ) :
    (∑ ell ∈ Finset.Icc 3 (n + 2), (1 : ℝ) / ((ell + 1).factorial : ℝ)) ≤
      (5 / 4) * (1 / 24 - 1 / ((n + 4).factorial : ℝ)) := by
  induction n with
  | zero =>
    have hempty : Finset.Icc (3 : ℕ) 2 = ∅ := Finset.Icc_eq_empty (by decide)
    norm_num [hempty, Nat.factorial_succ]
  | succ n ih =>
    change (∑ ell ∈ Finset.Icc 3 ((n + 2) + 1), (1 : ℝ) / ((ell + 1).factorial : ℝ)) ≤
      (5 / 4) * (1 / 24 - 1 / (((n + 4) + 1).factorial : ℝ))
    rw [Finset.sum_Icc_succ_top (by omega)]
    linarith only [ih, reciprocal_factorial_step (n + 4) (by omega)]

theorem homogeneousDegreeBound_tailEstimate (e : ℕ) (he : 2 ≤ e) (r : ℕ) (hr : 1 ≤ r) :
    96 * (∑ ell ∈ Finset.Icc 3 (r + 1),
      (homogeneousDegreeBound e (r + 1 - ell)).choose (ell + 1)) ≤
      5 * homogeneousDegreeBound e r ^ 2 := by
  have hsum : (∑ ell ∈ Finset.Icc 3 (r + 1), (1 : ℝ) / ((ell + 1).factorial : ℝ))
      ≤ (5 : ℝ) / 96 := by
    have hh := reciprocal_factorial_sum (r - 1)
    rw [show r - 1 + 2 = r + 1 by omega] at hh
    have hnonneg : (0 : ℝ) ≤ 1 / (((r - 1 + 4).factorial : ℝ)) := by positivity
    linarith only [hh, hnonneg]
  have h : (∑ ell ∈ Finset.Icc 3 (r + 1),
      ((homogeneousDegreeBound e (r + 1 - ell)).choose (ell + 1) : ℝ)) ≤
      (5 / 96 : ℝ) * (homogeneousDegreeBound e r : ℝ) ^ 2 := calc
    _ ≤ ∑ ell ∈ Finset.Icc 3 (r + 1),
        (homogeneousDegreeBound e r : ℝ) ^ 2 * (1 / ((ell + 1).factorial : ℝ)) := by
      apply Finset.sum_le_sum
      intro ell hell
      obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hell
      have hi : r + 1 - ell + (ell - 2) + 1 = r := by omega
      have hp : ell - 2 + 3 = ell + 1 := by omega
      have hpow := bound_pow_le_sq_later e he (r + 1 - ell) (ell - 2)
      rw [hi, hp] at hpow
      have hpow' : (homogeneousDegreeBound e (r + 1 - ell) : ℝ) ^ (ell + 1) ≤
          (homogeneousDegreeBound e r : ℝ) ^ 2 := by exact_mod_cast hpow
      rw [mul_one_div]
      exact (Nat.choose_le_pow_div (ell + 1) _).trans
        (div_le_div_of_nonneg_right hpow' (by positivity))
    _ = (homogeneousDegreeBound e r : ℝ) ^ 2 *
        ∑ ell ∈ Finset.Icc 3 (r + 1), (1 : ℝ) / ((ell + 1).factorial : ℝ) := by
      rw [Finset.mul_sum]
    _ ≤ _ := by
      rw [mul_comm (5 / 96 : ℝ)]
      exact mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
  have hscaled : (96 : ℝ) * (∑ ell ∈ Finset.Icc 3 (r + 1),
      ((homogeneousDegreeBound e (r + 1 - ell)).choose (ell + 1) : ℝ)) ≤
      5 * (homogeneousDegreeBound e r : ℝ) ^ 2 := by
    linarith only [h]
  exact_mod_cast hscaled

theorem homogeneousDegreeBound_square (e : ℕ) (he : 2 ≤ e) (r : ℕ) (hr : 1 ≤ r) :
    homogeneousDegreeBound e (r + 1) ≤ homogeneousDegreeBound e r ^ 2 := by
  have ha : 8 ≤ homogeneousDegreeBound e r := by
    simpa only [Nat.sub_add_cancel hr] using eight_le_bound e he (r - 1)
  have hsq : 64 ≤ homogeneousDegreeBound e r ^ 2 := Nat.pow_le_pow_left ha 2
  have hc : 2 * (homogeneousDegreeBound e r).choose 2 ≤ homogeneousDegreeBound e r ^ 2 := by
    have h : (2 : ℝ) * ((homogeneousDegreeBound e r).choose 2 : ℝ) ≤
        (homogeneousDegreeBound e r : ℝ) ^ 2 := by
      rw [Nat.cast_choose_two]
      linarith only [Nat.cast_nonneg (α := ℝ) (homogeneousDegreeBound e r)]
    exact_mod_cast h
  have ht := homogeneousDegreeBound_tailEstimate e he r hr
  rw [homogeneousDegreeBound_step e r hr]
  omega

theorem homogeneousDegreeBound_estimate (e : ℕ) (he : 2 ≤ e) (r : ℕ) :
    (homogeneousDegreeBound e (r + 1) : ℝ) ≤
      2 * ((e : ℝ) ^ 2 / 2 + e) ^ (2 ^ (r + 1) : ℕ) := by
  let C : ℝ := (e : ℝ) ^ 2 / 2 + e
  have h₁ : ∀ j : ℕ, homogeneousDegreeBound e (j + 1) ≤ (e ^ 2 + 2 * e) ^ (2 ^ j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      calc
        _ ≤ homogeneousDegreeBound e (j + 1) ^ 2 :=
          homogeneousDegreeBound_square e he (j + 1) (by omega)
        _ ≤ ((e ^ 2 + 2 * e) ^ (2 ^ j)) ^ 2 := Nat.pow_le_pow_left ih 2
        _ = _ := by rw [← pow_mul, pow_succ (2 : ℕ) j]
  have h₂ : (homogeneousDegreeBound e (r + 1) : ℝ) ≤
      ((e : ℝ) ^ 2 + 2 * e) ^ (2 ^ r : ℕ) := by exact_mod_cast h₁ r
  have he' : (2 : ℝ) ≤ e := by exact_mod_cast he
  have hC : 2 ≤ C := by dsimp [C]; nlinarith only [he', sq_nonneg (e : ℝ)]
  have hCnonneg : 0 ≤ C := by linarith only [hC]
  calc
    _ ≤ ((e : ℝ) ^ 2 + 2 * e) ^ (2 ^ r : ℕ) := h₂
    _ = (2 * C) ^ (2 ^ r : ℕ) := by congr 1; dsimp [C]; ring
    _ ≤ (C ^ 2) ^ (2 ^ r : ℕ) := by
      apply pow_le_pow_left₀ (by positivity)
      nlinarith only [mul_nonneg hCnonneg (sub_nonneg.mpr hC)]
    _ = C ^ (2 ^ (r + 1) : ℕ) := by rw [← pow_mul, pow_succ', Nat.mul_comm 2]
    _ ≤ 2 * C ^ (2 ^ (r + 1) : ℕ) := by
      have hn : 0 ≤ C ^ (2 ^ (r + 1) : ℕ) := pow_nonneg hCnonneg _
      linarith only [hn]

end JointGeometry

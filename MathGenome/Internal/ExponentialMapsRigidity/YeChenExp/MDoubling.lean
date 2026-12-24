import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MDoubling
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MAdjacent
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MAvoid
import Mathlib.Data.Nat.Log

open Function
open scoped ENNReal

namespace YeChenExp

private theorem closestModulus_antitone (c : ℂ) {i j : ℕ}
    (hi : 1 ≤ i) (hij : i ≤ j) :
    (b c j).toReal ≤ (b c i).toReal :=
  ENNReal.toReal_mono (b_finite c hi).ne (b_antitone c hij)

private theorem closestModulus_le_orbit (c : ℂ) {i j : ℕ}
    (hi : 1 ≤ i) (hij : i ≤ j) :
    (b c j).toReal ≤ ‖a c i‖ := by
  have h : b c j ≤ ENNReal.ofReal ‖a c i‖ :=
    Finset.inf_le (Finset.mem_Icc.mpr ⟨hi, hij⟩)
  simpa using ENNReal.toReal_mono ENNReal.ofReal_ne_top h

private theorem closestModulus_attained (c : ℂ) {j : ℕ} (hj : 1 ≤ j) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ j ∧ (b c j).toReal = ‖a c i‖ := by
  have hne : (Finset.Icc 1 j).Nonempty :=
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hj⟩⟩
  obtain ⟨i, hi, hmin⟩ :=
    Finset.exists_mem_eq_inf _ hne (fun i => ENNReal.ofReal ‖a c i‖)
  change b c j = _ at hmin
  exact ⟨i, (Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2,
    by simp [hmin]⟩

private theorem polynomial_lower_bound {B : ℕ → ℝ}
    (hB : ∀ i j, 1 ≤ i → i ≤ j → B j ≤ B i)
    (hnonneg : ∀ n, 0 ≤ B n) (hpos : 0 < B 1) (C : ℝ)
    (hdouble : ∀ n, 1 ≤ n → B n ≤ C * B (2 * n)) :
    ∃ κ β : ℝ, 0 < κ ∧ 0 < β ∧
      ∀ n : ℕ, 1 ≤ n → κ * (n : ℝ) ^ (-β) ≤ B n := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt C (show (1 : ℝ) < 2 by norm_num)
  let Q : ℝ := 2 ^ (m + 1)
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hCQ : C ≤ Q := by
    dsimp [Q]
    rw [pow_succ]
    linarith [pow_pos (show (0 : ℝ) < 2 by norm_num) m]
  have hdyadic : ∀ k : ℕ, B 1 ≤ Q ^ k * B (2 ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk : 1 ≤ (2 : ℕ) ^ k := Nat.one_le_pow k 2 (by decide)
      have hstep := hdouble (2 ^ k) hk
      calc
        B 1 ≤ Q ^ k * B (2 ^ k) := ih
        _ ≤ Q ^ k * (C * B (2 * 2 ^ k)) :=
          mul_le_mul_of_nonneg_left hstep (pow_nonneg hQ.le k)
        _ ≤ Q ^ k * (Q * B (2 * 2 ^ k)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCQ (hnonneg _))
            (pow_nonneg hQ.le k)
        _ = Q ^ (k + 1) * B (2 ^ (k + 1)) := by
          rw [pow_succ Q, pow_succ (2 : ℕ), Nat.mul_comm (2 ^ k) 2, mul_assoc]
  refine ⟨B 1 / Q, ((m + 1 : ℕ) : ℝ), div_pos hpos hQ, by positivity, ?_⟩
  intro n hn
  let k := Nat.log 2 n
  have hk : (2 : ℕ) ^ k ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hnk : n ≤ (2 : ℕ) ^ (k + 1) := (Nat.lt_pow_succ_log_self (by decide) n).le
  have hcast : (2 : ℝ) ^ k ≤ (n : ℝ) := by exact_mod_cast hk
  have hpower : Q ^ k ≤ (n : ℝ) ^ (m + 1) := by
    dsimp [Q]
    rw [← pow_mul, Nat.mul_comm (m + 1) k, pow_mul]
    exact pow_le_pow_left₀ (by positivity) hcast _
  have hscale := (div_le_iff₀ (pow_pos hQ (k + 1))).mpr
    (by simpa only [mul_comm] using hdyadic (k + 1))
  rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ n), Real.rpow_natCast,
    ← div_eq_mul_inv, div_div]
  calc
    B 1 / (Q * (n : ℝ) ^ (m + 1)) ≤ B 1 / Q ^ (k + 1) := by
      apply div_le_div_of_nonneg_left hpos.le (pow_pos hQ _)
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left hpower hQ.le
    _ ≤ B (2 ^ (k + 1)) := hscale
    _ ≤ B n := hB n _ hn hnk

/-- The doubling and polynomial lower bounds for the closest singular return
moduli in Proposition 14.1. -/
theorem closest_return_doubling :
    Specs.YeChenExp.MDoubling.closest_return_doubling_type := by
  intro c μ hregime
  obtain ⟨δ, hδ, hav⟩ := disk_avoidance c μ hregime
  obtain ⟨A, _, hstep⟩ := adjacent_return_bound c μ hregime
  let B := fun n => (b c n).toReal
  let C : ℝ := max 1 (max A (A / δ))
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  have hAC : A ≤ C := (le_max_left ..).trans (le_max_right ..)
  have hδC : A / δ ≤ C := (le_max_right ..).trans (le_max_right ..)
  have hmono : ∀ i j, 1 ≤ i → i ≤ j → B j ≤ B i :=
    fun _ _ hi hij => closestModulus_antitone c hi hij
  have hdouble : ∀ N, 1 ≤ N → B N ≤ C * B (2 * N) := by
    intro N hN
    obtain ⟨p, hp, hp₂, hmin⟩ := closestModulus_attained c (j := 2 * N) (by omega)
    have hval : B p = B (2 * N) := by
      refine le_antisymm ?_ (hmono p (2 * N) hp hp₂)
      exact (closestModulus_le_orbit c hp le_rfl).trans_eq hmin.symm
    by_cases hpN : p ≤ N
    · calc
        B N ≤ B p := hmono p N hp hpN
        _ = B (2 * N) := hval
        _ ≤ C * B (2 * N) :=
          le_mul_of_one_le_left ENNReal.toReal_nonneg (le_max_left ..)
    have hp₁ : 1 ≤ p - 1 := by omega
    obtain ⟨l, hl, hlp, hprev⟩ := closestModulus_attained c hp₁
    have hdrop : B (p - 1) ≤ A * B (2 * N) := by
      rw [← hval]
      exact hstep p (by omega)
    by_cases hlN : l ≤ N
    · calc
        B N ≤ ‖a c l‖ := closestModulus_le_orbit c hl hlN
        _ = B (p - 1) := hprev.symm
        _ ≤ A * B (2 * N) := hdrop
        _ ≤ C * B (2 * N) := mul_le_mul_of_nonneg_right hAC ENNReal.toReal_nonneg
    -- Both minimizing times exceed N, so their positive time difference is at most N.
    have hiterate : (f c)^[p - l] (a c l) = a c p := by
      have hadd : p - l + l = p := by omega
      simp only [a, ← Function.iterate_add_apply, hadd]
    have hless : ‖a c p‖ ≤ ‖a c l‖ := by
      rw [← hmin, ← hprev]
      exact hmono (p - 1) (2 * N) hp₁ (by omega)
    have hreturn : δ * B N ≤ B (p - 1) := by
      have havoid := hav N (p - l) (by omega) (by omega) (a c l)
      change δ * B N ≤ max ‖a c l‖ ‖(f c)^[p - l] (a c l)‖ at havoid
      rwa [hiterate, max_eq_left hless, ← hprev] at havoid
    calc
      B N ≤ (A * B (2 * N)) / δ :=
        (le_div_iff₀ hδ).mpr (by simpa only [mul_comm] using hreturn.trans hdrop)
      _ = (A / δ) * B (2 * N) := by ring
      _ ≤ C * B (2 * N) := mul_le_mul_of_nonneg_right hδC ENNReal.toReal_nonneg
  have hpos : 0 < B 1 :=
    ENNReal.toReal_pos (b_positive hregime.1.1 1).ne' (b_finite c Nat.one_pos).ne
  obtain ⟨κ, β, hκ, hβ, hpoly⟩ :=
    polynomial_lower_bound hmono (fun _ => ENNReal.toReal_nonneg) hpos C hdouble
  exact ⟨C, κ, β, hC, hκ, hβ, fun N hN =>
    ⟨hmono N (2 * N) hN (by omega), hdouble N hN, hpoly N hN⟩⟩

end YeChenExp

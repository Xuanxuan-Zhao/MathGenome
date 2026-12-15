import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineReverse
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineEulerSum
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineUnitPhase
import Mathlib.Analysis.PSeries

open scoped BigOperators

namespace OrdinaryV89.AffineReverse

open Finset
open AffineConvolutions (reverseCoefficient unitPhase)
open AffineConvolutionsSpec (reverseLocalCoefficient)

/-- The triangle of indices in a truncated Cauchy product is contained in the
rectangle of indices of the two corresponding partial sums. -/
private theorem triangular_sum_le (x y : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hy : ∀ i, 0 ≤ y i) (N : ℕ) :
    (∑ n ∈ range N, ∑ i ∈ range n, x i * y (n - 1 - i)) ≤
      (∑ i ∈ range N, x i) * (∑ j ∈ range N, y j) := by
  cases N with
  | zero => simp
  | succ N =>
    calc
      _ = ∑ n ∈ range N, ∑ i ∈ range (n + 1), x i * y (n - i) := by
        rw [sum_range_succ']
        simp
      _ = ∑ i ∈ range N, ∑ j ∈ range (N - i), x i * y j :=
        sum_range_diag_flip N (fun i j ↦ x i * y j)
      _ ≤ ∑ i ∈ range N, x i * ∑ j ∈ range (N + 1), y j := by
        apply sum_le_sum
        intro i _
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun j _ _ ↦ hy j)) (hx i)
      _ ≤ _ := by
        rw [← sum_mul, sum_range_succ (f := x)]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (hx N))
          (sum_nonneg fun j _ ↦ hy j)

/-- The sum of the reciprocal powers starting at exponent m. -/
private theorem reciprocal_powers {r : ℝ} (hr : 1 < r) (m : ℕ) :
    Summable (fun j : ℕ ↦ 1 / r ^ (j + m)) ∧
      (∑' j : ℕ, 1 / r ^ (j + m)) = 1 / (r ^ m * (1 - r⁻¹)) := by
  have h0 : 0 ≤ r⁻¹ := by positivity
  have h1 : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
  have hgeom := summable_geometric_of_lt_one h0 h1
  have heq (j : ℕ) : 1 / r ^ (j + m) = (r⁻¹) ^ m * (r⁻¹) ^ j := by
    rw [one_div, ← inv_pow, pow_add, mul_comm]
  simp only [heq]
  refine ⟨hgeom.mul_left _, ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one h0 h1, inv_pow, ← mul_inv, one_div]

private theorem reciprocal_first {r : ℝ} (hr : 1 < r) :
    (∑' j : ℕ, 1 / r ^ (j + 1)) = 1 / (r - 1) := by
  rw [(reciprocal_powers hr 1).2, pow_one]
  have hr0 : r ≠ 0 := by positivity
  congr 1
  field_simp

private theorem reciprocal_second {r : ℝ} (hr : 1 < r) :
    (∑' j : ℕ, 1 / r ^ (j + 2)) = 1 / (r * (r - 1)) := by
  rw [(reciprocal_powers hr 2).2]
  have hr0 : r ≠ 0 := by positivity
  congr 1
  field_simp

private theorem reverse_prime_power_recurrence (b : ArithmeticSequence) (p : ℕ)
    (hp : p.Prime) (hp2 : p ≠ 2) (j : ℕ) :
    reverseCoefficient b (p ^ (j + 1)) =
      unitPhase b p ^ (j + 1) - b (p ^ (j + 1)) -
        ∑ i ∈ range j, reverseCoefficient b (p ^ (i + 1)) * b (p ^ (j - i)) := by
  have hcoeff (k : ℕ) := (AffineConvolutions.reverse_coefficient b).2.2 p k hp hp2
  simp only [hcoeff]
  conv_lhs => rw [reverseLocalCoefficient, ite_eq_right (Nat.succ_ne_zero j)]
  rw [Fin.sum_univ_eq_sum_range
    (fun i ↦ reverseLocalCoefficient b p i * b (p ^ (j + 1 - i))) (j + 1),
    sum_range_succ']
  have hz : reverseLocalCoefficient b p 0 = 1 := by
    rw [reverseLocalCoefficient, ite_eq_left rfl]
  have hsub (i : ℕ) : j + 1 - (i + 1) = j - i := by omega
  simp only [hz, Nat.sub_zero, one_mul, hsub]
  ring

theorem reverse_local_bound : AffineReverseSpec.reverseLocalBoundStatement := by
  intro b hb hm p hp hp2
  let r : ℝ := p
  have hr3 : (3 : ℝ) ≤ r := by
    have : 3 ≤ p := by have := hp.two_le; omega
    change (3 : ℝ) ≤ (p : ℝ)
    exact_mod_cast this
  have hr : 1 < r := by linarith
  have hr0 : 0 < r := by linarith
  let x (j : ℕ) := ‖reverseCoefficient b (p ^ (j + 1))‖ / r ^ (j + 1)
  let y (j : ℕ) := 1 / r ^ (j + 1)
  let d (j : ℕ) := ‖unitPhase b p ^ (j + 1) - b (p ^ (j + 1))‖ / r ^ (j + 1)
  let D := (1 - ‖b p‖) / r + 2 / (r * (r - 1))
  have hx (j) : 0 ≤ x j := by dsimp [x]; positivity
  have hy (j) : 0 ≤ y j := by dsimp [y]; positivity
  have hd (j) : 0 ≤ d j := by dsimp [d]; positivity
  have hd₀ : d 0 = (1 - ‖b p‖) / r := by
    simpa only [d, Nat.zero_add, pow_one, norm_sub_rev] using
      congrArg (fun a : ℝ ↦ a / r) (AffineUnitPhase.norm_sub_unitPhase_prime b hb hm p hp)
  have hd_tail (j) : d (j + 1) ≤ 2 / r ^ (j + 2) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact (norm_sub_le _ _).trans (by
      rw [Complex.norm_pow, AffineUnitPhase.norm_unitPhase b hb hm p hp.pos, one_pow]
      have := hb (p ^ (j + 2)) (pow_pos hp.pos _)
      linarith)
  have hds : Summable d := by
    apply (summable_nat_add_iff 1).mp
    exact ((reciprocal_powers hr 2).1.mul_left 2).of_nonneg_of_le
      (fun j ↦ hd (j + 1)) (fun j ↦ by simpa only [mul_one_div] using hd_tail j)
  have hd_bound : ∑' j, d j ≤ D := by
    rw [hds.tsum_eq_zero_add, hd₀]
    apply add_le_add_right
    calc
      (∑' j : ℕ, d (j + 1)) ≤ ∑' j : ℕ, 2 * (1 / r ^ (j + 2)) :=
        (hds.comp_injective (fun _ _ h ↦ Nat.add_right_cancel h)).tsum_le_tsum
          (fun j ↦ by simpa only [mul_one_div] using hd_tail j)
          ((reciprocal_powers hr 2).1.mul_left 2)
      _ = _ := by rw [tsum_mul_left, reciprocal_second hr, mul_one_div]
  have hrec (j : ℕ) : x j ≤ d j + ∑ i ∈ range j, x i * y (j - 1 - i) := by
    rw [show x j = ‖reverseCoefficient b (p ^ (j + 1))‖ / r ^ (j + 1) by rfl,
      reverse_prime_power_recurrence b p hp hp2 j]
    calc
      _ ≤ (‖unitPhase b p ^ (j + 1) - b (p ^ (j + 1))‖ +
            ∑ i ∈ range j, ‖reverseCoefficient b (p ^ (i + 1)) * b (p ^ (j - i))‖) /
              r ^ (j + 1) :=
        div_le_div_of_nonneg_right ((norm_sub_le _ _).trans
          (add_le_add_right (norm_sum_le _ _) _)) (by positivity)
      _ ≤ _ := by
        rw [add_div, sum_div]
        apply add_le_add_right
        apply sum_le_sum
        intro i hi
        have hlt := mem_range.mp hi
        have hexp : (i + 1) + (j - 1 - i + 1) = j + 1 := by omega
        dsimp [x, y]
        rw [div_mul_div_comm, mul_one, ← pow_add, hexp, Complex.norm_mul]
        exact div_le_div_of_nonneg_right
          (mul_le_of_le_one_right (norm_nonneg _) (hb _ (pow_pos hp.pos _))) (by positivity)
  have hpartial (N : ℕ) : (∑ i ∈ range N, x i) ≤ 2 * D := by
    let S := ∑ i ∈ range N, x i
    have hS : 0 ≤ S := sum_nonneg fun i _ ↦ hx i
    have hY : (∑ j ∈ range N, y j) ≤ 1 / 2 := by
      calc
        _ ≤ ∑' j : ℕ, y j := (reciprocal_powers hr 1).1.sum_le_tsum _ (fun j _ ↦ hy j)
        _ = 1 / (r - 1) := reciprocal_first hr
        _ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hle : S ≤ D + S * (1 / 2) := by
      calc
        S ≤ ∑ i ∈ range N, (d i + ∑ k ∈ range i, x k * y (i - 1 - k)) :=
          sum_le_sum fun i _ ↦ hrec i
        _ ≤ D + S * (∑ j ∈ range N, y j) := by
          rw [sum_add_distrib]
          exact add_le_add (le_trans (hds.sum_le_tsum _ fun j _ ↦ hd j) hd_bound)
            (triangular_sum_le x y hx hy N)
        _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left hY hS) _
    linarith
  have hsum := summable_of_sum_range_le hx hpartial
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le hpartial⟩

private theorem reverse_at_two (b : ArithmeticSequence) (hb : OneBounded b)
    (hm : Multiplicative b) :
    Summable (fun j : ℕ ↦ ‖reverseCoefficient b (2 ^ (j + 1))‖ / (2 : ℝ) ^ (j + 1)) ∧
      (∑' j : ℕ, ‖reverseCoefficient b (2 ^ (j + 1))‖ / (2 : ℝ) ^ (j + 1)) = 1 := by
  have hr : (1 : ℝ) < 2 := by norm_num
  simp only [(AffineConvolutions.reverse_coefficient b).2.1, Complex.norm_pow,
    AffineUnitPhase.norm_unitPhase b hb hm 2 Nat.prime_two.pos, one_pow]
  exact ⟨(reciprocal_powers hr 1).1, by rw [reciprocal_first hr]; norm_num⟩

theorem reverse_convolution : AffineReverseSpec.reverseConvolutionStatement := by
  intro b hb hm hdeficit
  have hmul := (AffineConvolutions.reverse_coefficient b).1
  refine ⟨hmul, fun n hn ↦ (AffineConvolutions.convolution_identities b hm n hn).2, ?_⟩
  let M (p : Nat.Primes) := 2 * ((1 - ‖b p.val‖) / (p.val : ℝ)) + 8 * (1 / (p.val : ℝ) ^ 2)
  have hsq : Summable (fun p : Nat.Primes ↦ 1 / (p.val : ℝ) ^ 2) :=
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ))).comp_injective
      Subtype.val_injective
  have hM : Summable M := (hdeficit.mul_left 2).add (hsq.mul_left 8)
  have hlocal (p : Nat.Primes) :
      Summable (fun j : ℕ ↦
        ‖reverseCoefficient b (p.val ^ (j + 1))‖ / (p.val : ℝ) ^ (j + 1)) ∧
      (∑' j : ℕ, ‖reverseCoefficient b (p.val ^ (j + 1))‖ / (p.val : ℝ) ^ (j + 1)) ≤ M p := by
    rcases p with ⟨p, hp⟩
    by_cases h : p = 2
    · subst p
      obtain ⟨hs, ht⟩ := reverse_at_two b hb hm
      refine ⟨hs, ?_⟩
      change (∑' j : ℕ, ‖reverseCoefficient b (2 ^ (j + 1))‖ / (2 : ℝ) ^ (j + 1)) ≤ _
      rw [ht]
      have hnorm := hb 2 Nat.prime_two.pos
      dsimp [M]
      norm_num
      linarith
    · obtain ⟨hs, ht⟩ := reverse_local_bound b hb hm p hp h
      refine ⟨hs, ht.trans ?_⟩
      have hr : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      have hden : (p : ℝ) ^ 2 / 2 ≤ (p : ℝ) * ((p : ℝ) - 1) := by
        nlinarith [mul_nonneg (show 0 ≤ (p : ℝ) by positivity)
          (show 0 ≤ (p : ℝ) - 2 by linarith)]
      have htail : 2 / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 4 * (1 / (p : ℝ) ^ 2) := by
        calc
          _ ≤ 2 / ((p : ℝ) ^ 2 / 2) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
          _ = _ := by ring
      dsimp [M]
      linarith
  exact (AffineEulerSum.summable_norm_div (reverseCoefficient b) hmul
    (fun p ↦ (hlocal p).1)
    (hM.of_nonneg_of_le (fun p ↦ tsum_nonneg (fun j ↦ by positivity))
      (fun p ↦ (hlocal p).2))).1

end OrdinaryV89.AffineReverse

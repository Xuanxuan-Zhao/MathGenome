import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ShortCube
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.BiasMoment
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineCubeRaise
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CubeIntervals
import Mathlib.Analysis.MeanInequalitiesPow
import Batteries.Tactic.OpenPrivate

open Finset MeasureTheory
open scoped BigOperators

namespace OrdinaryV89.ShortCube

open LocalUniformity (ShortInterval finiteAverage)
open LocalUniformity.CubeSpec (cornerProduct intervalCubes intervalCubeMean intervalGowers)
open LocalUniformity.SimultaneousModelSpec (meanLocalGowers)
open AffineCubeTransferSpec (translatedBlock)
open ShortCubeSpec

open private integral_nat from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CubeIntervals

private theorem block_bounds (s H : ℕ) (hs : 0 < s) (g : ArithmeticSequence)
    (hg : OneBounded g) (n : ℕ) :
    0 ≤ A s H g n ∧ A s H g n ≤ 1 :=
  AffineCubeCs.intervalGowers_bounds _ _ hs (fun _ _ => zeroExtend_mem_K g hg _)

/-- Changing the integer start from the first letter to the base of the window
changes the endpoint estimate by at most one cell for the lower bound. -/
private theorem integral_le_shifted_sum (s H : ℕ) (hs : 2 ≤ s)
    (g : ArithmeticSequence) (hg : OneBounded g) (X : ℝ) (hX : 1 ≤ X) :
    X * meanLocalGowers s g X H ≤
      (∑ n ∈ Ioc ⌊X⌋₊ ⌊2 * X⌋₊, A s H g (n + 1)) + 1 := by
  let L : ℕ := ⌊X⌋₊
  let U : ℕ := ⌊2 * X⌋₊
  let f : ℝ → ℝ := fun x => intervalGowers s ⟨x, H⟩ (zeroExtend g)
  have hLU : L ≤ U := Nat.floor_mono (by linarith)
  have hlo : X ≤ ((L + 1 : ℕ) : ℝ) := by
    simpa [L] using (Nat.lt_floor_add_one X).le
  have hmid : ((L + 1 : ℕ) : ℝ) ≤ 2 * X := by
    have := Nat.floor_le (show 0 ≤ X by linarith)
    push_cast
    change (⌊X⌋₊ : ℝ) + 1 ≤ 2 * X
    linarith
  have hhi : 2 * X ≤ ((U + 1 : ℕ) : ℝ) := by
    simpa [U] using (Nat.lt_floor_add_one (2 * X)).le
  have hbounds (x : ℝ) : 0 ≤ f x ∧ f x ≤ 1 :=
    AffineCubeCs.intervalGowers_bounds _ _ (by omega) (fun _ _ => zeroExtend_mem_K g hg _)
  have hi (a b : ℝ) : IntervalIntegrable f volume a b :=
    CubeIntervals.intervalIntegrable s H g hs hg a b
  have hset : X * meanLocalGowers s g X H = ∫ x in X..(2 * X), f x := by
    rw [meanLocalGowers, intervalIntegral.integral_of_le (by linarith),
      ← integral_Icc_eq_integral_Ioc]
    change X * ((∫ x in Set.Icc X (2 * X), f x) / X) = _
    field_simp [show X ≠ 0 by linarith]
  rw [hset]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hi X (L + 1 : ℕ)) (hi (L + 1 : ℕ) (2 * X))
  have hcut := intervalIntegral.integral_add_adjacent_intervals
    (hi (L + 1 : ℕ) (2 * X)) (hi (2 * X) (U + 1 : ℕ))
  have hend := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := X) (b := ((L + 1 : ℕ) : ℝ)) (f := f) (C := 1) fun x _ => by
      simpa only [Real.norm_of_nonneg (hbounds x).1] using (hbounds x).2
  rw [Real.norm_eq_abs, one_mul, abs_of_nonneg (sub_nonneg.mpr hlo)] at hend
  have hend' : (∫ x in X..((L + 1 : ℕ) : ℝ), f x) ≤ 1 := by
    have hfloor : (L : ℝ) ≤ X := Nat.floor_le (by linarith)
    change (∫ x in X..((L + 1 : ℕ) : ℝ), f x) ≤ 1
    calc
      _ ≤ _ := le_abs_self _
      _ ≤ _ := hend
      _ ≤ 1 := by push_cast; linarith
  have htail := intervalIntegral.integral_nonneg hhi (f := f) (μ := volume)
    fun x _ => (hbounds x).1
  have hexact := integral_nat s H g hs hg (a := L + 1) (c := U + 1) (by omega)
  have hshift :
      ∑ n ∈ Ioc (L + 1) (U + 1), A s H g n =
        ∑ n ∈ Ioc L U, A s H g (n + 1) := by
    symm
    refine sum_bij (fun n _ => n + 1) ?_ ?_ ?_ (fun _ _ => rfl)
    · simp only [mem_Ioc]
      omega
    · intro n _ m _ h
      omega
    · intro n hn
      simp only [mem_Ioc] at hn
      refine ⟨n - 1, mem_Ioc.mpr ⟨?_, ?_⟩, ?_⟩ <;> omega
  rw [hshift] at hexact
  change (∫ x in ((L + 1 : ℕ) : ℝ)..((U + 1 : ℕ) : ℝ), f x) = _ at hexact
  change (∫ x in X..(2 * X), f x) ≤ (∑ n ∈ Ioc L U, A s H g (n + 1)) + 1
  linarith

private theorem fullCubeMean_eq (s H : ℕ) (hs : 0 < s) (g : ArithmeticSequence) (X : ℝ) :
    (fullCubeMean s H g X).re =
      (∑ n ∈ Ioc ⌊X⌋₊ ⌊2 * X⌋₊, A s H g (n + 1) ^ (2 ^ s : ℕ)) / X := by
  let f (n : ℕ) : IntegerSequence := fun a => zeroExtend g ((n : ℤ) + a)
  let I := translatedBlock 1 H
  let S := Ioc ⌊X⌋₊ ⌊2 * X⌋₊
  have hswap : fullCubeMean s H g X =
      (∑ n ∈ S, intervalCubeMean (j := s) I (fun _ => f n)) / (X : ℂ) := by
    simp only [fullCubeMean, intervalCubeMean, finiteAverage, Finset.expect_eq_sum_div_card]
    change ((∑ c ∈ intervalCubes s I, (∑ n ∈ S, cornerProduct (fun _ => f n) c.1 c.2) /
      (X : ℂ)) / ((intervalCubes s I).card : ℂ)) =
        (∑ n ∈ S, (∑ c ∈ intervalCubes s I, cornerProduct (fun _ => f n) c.1 c.2) /
          ((intervalCubes s I).card : ℂ)) / (X : ℂ)
    rw [← sum_div, ← sum_div, div_right_comm _ (X : ℂ)]
    rw [sum_comm]
  rw [hswap]
  have hpower (n : ℕ) : intervalCubeMean (j := s) I (fun _ => f n) =
      ((A s H g (n + 1) ^ (2 ^ s : ℕ) : ℝ) : ℂ) := by
    rw [AffineCubeTransfer.translatedCubeMean s 1 H]
    have h := (AffineCubeCs.intervalCube_power (s := s) (blockInterval H)
      (fun a => f n (1 + a)) hs).2.2
    simpa only [A, blockGowers, f, Nat.cast_add, Nat.cast_one, add_assoc] using h
  simp only [hpower, ← Complex.ofReal_sum, ← Complex.ofReal_div, Complex.ofReal_re, S]

private theorem pow_sum_lower {X e : ℝ} {S : Finset ℕ} {z : ℕ → ℝ} (p : ℕ)
    (hX : 0 < X) (he : 0 < e) (hcard : (S.card : ℝ) ≤ 2 * X)
    (hz : ∀ n ∈ S, 0 ≤ z n) (hz' : ∀ n ∈ S, z n ≤ 1)
    (hsum : e * X ≤ ∑ n ∈ S, z n) :
    e * (e / 2) ^ p ≤ (∑ n ∈ S, z n ^ p) / X := by
  have hN : e * X ≤ (S.card : ℝ) :=
    hsum.trans (by simpa using sum_le_sum hz')
  have hNp := (mul_pos he hX).trans_le hN
  have hweight : ∑ n ∈ S, (S.card : ℝ)⁻¹ = 1 := by
    simp [ne_of_gt hNp]
  have hjensen := Real.pow_arith_mean_le_arith_mean_pow S
    (fun _ => (S.card : ℝ)⁻¹) z (fun _ _ => by positivity) hweight hz p
  simp only [mul_comm (S.card : ℝ)⁻¹, ← div_eq_mul_inv] at hjensen
  rw [← sum_div, ← sum_div] at hjensen
  have havg : e / 2 ≤ (∑ n ∈ S, z n) / (S.card : ℝ) := by
    apply (le_div_iff₀ hNp).2
    calc
      (e / 2) * (S.card : ℝ) ≤ (e / 2) * (2 * X) :=
        mul_le_mul_of_nonneg_left hcard (by positivity)
      _ = e * X := by ring
      _ ≤ _ := hsum
  have hpow := (pow_le_pow_left₀ (by positivity) havg p).trans hjensen
  apply (le_div_iff₀ hX).2
  calc
    e * (e / 2) ^ p * X = (e * X) * (e / 2) ^ p := by ring
    _ ≤ (S.card : ℝ) * (e / 2) ^ p := mul_le_mul_of_nonneg_right hN (by positivity)
    _ ≤ ∑ n ∈ S, z n ^ p := by
      rw [mul_comm]
      exact (le_div_iff₀ hNp).1 hpow

universe u v

theorem fullCubeLowerBound : fullCubeLowerBoundStatement.{u, v} := by
  intro N k d M B F hF hk η hη j hj
  obtain ⟨b, hb, hbias⟩ := BiasMoment.positiveBiasMoment B F hF η hη
  obtain ⟨C, hC, hraise⟩ := AffineCubeRaise.intervalGowersRaise j (by omega)
  let e : ℝ := b / (2 * C)
  have he : 0 < e := by positivity
  refine ⟨e * (e / 2) ^ (2 ^ j : ℕ), max 1 (2 / b), by positivity, le_max_left _ _, ?_⟩
  intro g X H hg hX hH hHX hBias
  have hX1 : 1 ≤ X := (le_max_left _ _).trans hX
  have hXp : 0 < X := by linarith
  have hbX : 2 ≤ b * X := by
    have h := (div_le_iff₀ hb).1 ((le_max_right (1 : ℝ) (2 / b)).trans hX)
    simpa [mul_comm] using h
  let S := Ioc ⌊X⌋₊ ⌊2 * X⌋₊
  have hmean := (hbias g X H hg (by exact_mod_cast hH) hHX hBias).1
  have hint := integral_le_shifted_sum (k + 1) H (by omega) g hg X hX1
  have hsum : b / 2 * X ≤ ∑ n ∈ S, A (k + 1) H g (n + 1) := by
    have hm := mul_le_mul_of_nonneg_left hmean hXp.le
    change X * meanLocalGowers (k + 1) g X H ≤
      (∑ n ∈ S, A (k + 1) H g (n + 1)) + 1 at hint
    linarith [hm.trans hint]
  have hraise' (n : ℕ) : A (k + 1) H g (n + 1) ≤ C * A j H g (n + 1) := by
    simpa only [A, blockGowers, blockInterval, translatedBlock, Int.cast_zero, zero_sub] using
      hraise 0 (fun i => zeroExtend g (((n + 1 : ℕ) : ℤ) + i))
        (show 0 < H by omega) (show 0 < k + 1 by omega) hj
  have hs : e * X ≤ ∑ n ∈ S, A j H g (n + 1) := by
    apply (mul_le_mul_iff_right₀ hC).1
    calc
      C * (e * X) = b / 2 * X := by
        dsimp [e]
        field_simp
      _ ≤ ∑ n ∈ S, A (k + 1) H g (n + 1) := hsum
      _ ≤ C * (∑ n ∈ S, A j H g (n + 1)) := by
        simpa only [mul_sum] using sum_le_sum (fun n (_ : n ∈ S) => hraise' n)
  have hcard : (S.card : ℝ) ≤ 2 * X := by
    rw [show S.card = ⌊2 * X⌋₊ - ⌊X⌋₊ by simp [S]]
    exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le (by positivity))
  rw [fullCubeMean_eq j H (by omega)]
  exact pow_sum_lower _ hXp he hcard
    (fun n _ => (block_bounds j H (by omega) g hg (n + 1)).1)
    (fun n _ => (block_bounds j H (by omega) g hg (n + 1)).2) hs

end OrdinaryV89.ShortCube

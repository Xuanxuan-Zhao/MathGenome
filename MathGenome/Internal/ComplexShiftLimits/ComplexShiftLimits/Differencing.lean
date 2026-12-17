import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Differencing
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ScalarLeading
import Batteries.Tactic.OpenPrivate

open scoped BigOperators
open Finset LocalUniformity.ScalarLeadingSpec

namespace ComplexShiftLimits

open private correlation_neg norm_correlation_le
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ScalarLeading

private theorem sum_symmetric_shifts (H : ℕ) (hH : 0 < H) (f : ℤ → ℝ) :
    (∑ h ∈ Ioo (-(H : ℤ)) (H : ℤ), f h) =
      f 0 + ∑ h ∈ Ioo (0 : ℤ) (H : ℤ), (f h + f (-h)) := by
  let P := Ioo (0 : ℤ) (H : ℤ)
  let Q := P.image Neg.neg
  have hsplit : Ioo (-(H : ℤ)) (H : ℤ) = insert 0 (P ∪ Q) := by
    ext h
    simp only [P, Q, mem_Ioo, mem_insert, mem_union, mem_image]
    constructor
    · intro hh
      rcases lt_trichotomy h 0 with hn | hz | hp
      · exact Or.inr (Or.inr ⟨-h, by omega, neg_neg h⟩)
      · exact Or.inl hz
      · exact Or.inr (Or.inl ⟨hp, hh.2⟩)
    · rintro (rfl | hp | ⟨k, hk, rfl⟩) <;> omega
  have hd : Disjoint P Q := by
    apply disjoint_left.mpr
    simp only [P, Q, mem_Ioo, mem_image]
    rintro h hh ⟨k, hk, rfl⟩
    omega
  have hz : (0 : ℤ) ∉ P ∪ Q := by
    simp only [P, Q, mem_union, mem_Ioo, mem_image]
    rintro (hh | ⟨k, hk, he⟩) <;> omega
  rw [hsplit, sum_insert hz, sum_union hd, sum_add_distrib]
  rw [sum_image (show Set.InjOn (Neg.neg : ℤ → ℤ) P from neg_injective.injOn)]

private theorem segment_differencing (N H : ℕ) (z : ℤ → ℂ) (hH : 0 < H)
    (hb : ∀ n, ‖z n‖ ≤ 1) (hs : SupportedOnSegment N z) :
    ‖∑ n ∈ Icc 1 (N : ℤ), z n‖ ^ 2 ≤
      ((N : ℝ) + H) / (H : ℝ) *
        (N + 2 * ∑ h ∈ Ioo (0 : ℤ) (H : ℤ), ‖correlation z N h‖) := by
  have hHr : (0 : ℝ) < H := by exact_mod_cast hH
  have hterm (h : ℤ) (hh : h ∈ Ioo (-(H : ℤ)) (H : ℤ)) :
      ((((H : ℝ) - |(h : ℝ)|) : ℂ) * correlation z N h).re ≤
        (H : ℝ) * ‖correlation z N h‖ := by
    have hlow : -(H : ℝ) ≤ (h : ℝ) := by exact_mod_cast (mem_Ioo.mp hh).1.le
    have hhigh : (h : ℝ) ≤ H := by exact_mod_cast (mem_Ioo.mp hh).2.le
    have hw : 0 ≤ (H : ℝ) - |(h : ℝ)| := sub_nonneg.mpr (abs_le.mpr ⟨hlow, hhigh⟩)
    calc
      _ ≤ ‖(((H : ℝ) - |(h : ℝ)|) : ℂ) * correlation z N h‖ := Complex.re_le_norm _
      _ = ((H : ℝ) - |(h : ℝ)|) * ‖correlation z N h‖ := by
        rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw]
      _ ≤ _ := mul_le_mul_of_nonneg_right (sub_le_self _ (abs_nonneg _)) (norm_nonneg _)
  have hdiag : ‖correlation z N 0‖ ≤ (N : ℝ) := by
    simpa using norm_correlation_le N 0 z hs hb
  have hsum :
      (∑ h ∈ Ioo (-(H : ℤ)) (H : ℤ), (H : ℝ) * ‖correlation z N h‖) ≤
        (H : ℝ) * (N + 2 * ∑ h ∈ Ioo (0 : ℤ) (H : ℤ), ‖correlation z N h‖) := by
    rw [← mul_sum, sum_symmetric_shifts H hH]
    apply mul_le_mul_of_nonneg_left _ hHr.le
    simp only [correlation_neg N z hs, LocalUniformity.conjugate, norm_star, ← two_mul, ← mul_sum]
    exact add_le_add_left hdiag _
  calc
    _ ≤ ((N : ℝ) + H) / (H : ℝ) ^ 2 *
        (∑ h ∈ Ioo (-(H : ℤ)) (H : ℤ),
          ((((H : ℝ) - |(h : ℝ)|) : ℂ) * correlation z N h).re) := by
      simpa only [Complex.re_sum] using
        LocalUniformity.ScalarLeading.shiftInequality N H z hH hb hs
    _ ≤ ((N : ℝ) + H) / (H : ℝ) ^ 2 *
        ((H : ℝ) * (N + 2 * ∑ h ∈ Ioo (0 : ℤ) (H : ℤ), ‖correlation z N h‖)) :=
      mul_le_mul_of_nonneg_left ((sum_le_sum hterm).trans hsum) (by positivity)
    _ = _ := by field_simp

/-- The endpoint contribution in the differencing estimate on an integer interval. -/
theorem differencingWithEndpoints : Specs.ComplexShiftLimits.differencingWithEndpoints := by
  intro a b H z hH hb hs
  let S := Icc a b
  let N := S.card
  let w (n : ℤ) := z (n + a - 1)
  by_cases hab : a ≤ b
  · have hN : (N : ℤ) = b + 1 - a :=
      Int.card_Icc_of_le _ _ (by omega)
    have hmem (n : ℤ) : n ∈ Icc 1 (N : ℤ) ↔ n + a - 1 ∈ S := by
      simp only [S, mem_Icc]
      omega
    have hsupport : SupportedOnSegment N w := fun n hn =>
      hs _ (fun hm => hn ((hmem n).2 hm))
    have htranslate (g : ℤ → ℂ) :
        (∑ n ∈ Icc 1 (N : ℤ), g (n + a - 1)) = ∑ n ∈ S, g n := by
      apply sum_bij (fun n _ => n + a - 1)
      · exact fun n hn => (hmem n).1 hn
      · intro i hi j hj hij
        omega
      · intro j hj
        refine ⟨j - a + 1, (hmem _).2 ?_, by omega⟩
        rwa [show j - a + 1 + a - 1 = j by omega]
      · intros
        rfl
    have hc (h : ℤ) :
        correlation w N h = ∑ n ∈ S, z (n + h) * star (z n) := by
      unfold correlation
      simpa only [w, LocalUniformity.conjugate, show ∀ n : ℤ, n + h + a - 1 = n + a - 1 + h by
        intro n; omega] using htranslate (fun n => z (n + h) * star (z n))
    have he := segment_differencing N H w hH (fun n => hb _) hsupport
    change _ ≤ ((N : ℝ) + H) / (H : ℝ) *
      (N + 2 * ∑ h ∈ Ioo (0 : ℤ) (H : ℤ), ‖∑ n ∈ S, z (n + h) * star (z n)‖)
    simpa only [hc, show (∑ n ∈ Icc 1 (N : ℤ), w n) = ∑ n ∈ S, z n from htranslate z]
      using he
  · have hempty : Icc a b = ∅ := Icc_eq_empty (by omega)
    simp [hempty]

/-- The normalized differencing bound, with absolute constant 6. -/
theorem differencing : Specs.ComplexShiftLimits.differencing := by
  intro a b M H z hlen hH hHM hb hs
  let S := Icc ⌈a⌉ ⌊b⌋
  let N := (S.card : ℝ)
  let T := ∑ h ∈ Ioo (0 : ℤ) (H : ℤ), ‖∑ n ∈ S, z (n + h) * star (z n)‖
  have hHr : (0 : ℝ) < H := by exact_mod_cast hH
  have hM : 0 < M := hHr.trans_le hHM
  have hM1 : 1 ≤ M := (show (1 : ℝ) ≤ H by exact_mod_cast hH).trans hHM
  have hsupport (n : ℤ) (hn : n ∉ S) : z n = 0 := by
    apply hs n
    simpa only [S, mem_Icc, Int.ceil_le, Int.le_floor] using hn
  have hcard : N ≤ M + 1 := by
    by_cases h : ⌈a⌉ ≤ ⌊b⌋
    · have hc : (S.card : ℤ) = ⌊b⌋ + 1 - ⌈a⌉ := Int.card_Icc_of_le _ _ (by omega)
      have hcast := congrArg (fun k : ℤ => (k : ℝ)) hc
      push_cast at hcast
      change N = _ at hcast
      linarith [Int.floor_le b, Int.le_ceil a]
    · have he : S = ∅ := Icc_eq_empty (by omega)
      simpa [N, he] using add_nonneg hM.le (zero_le_one (α := ℝ))
  have hT : 0 ≤ T := sum_nonneg fun _ _ => norm_nonneg _
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have he : ‖∑ n ∈ S, z n‖ ^ 2 ≤ (N + H) / (H : ℝ) * (N + 2 * T) :=
    differencingWithEndpoints ⌈a⌉ ⌊b⌋ H z hH hb hsupport
  change ‖∑ n ∈ S, z n‖ ^ 2 / M ^ 2 ≤ 6 * (1 / (H : ℝ) + T / ((H : ℝ) * M))
  calc
    _ ≤ ((N + H) / (H : ℝ) * (N + 2 * T)) / M ^ 2 :=
      div_le_div_of_nonneg_right he (sq_nonneg M)
    _ ≤ ((3 * M) / (H : ℝ) * (2 * M + 2 * T)) / M ^ 2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg M)
      apply mul_le_mul
      · exact div_le_div_of_nonneg_right (by linarith) hHr.le
      · linarith
      · positivity
      · positivity
    _ = _ := by field_simp; ring

end ComplexShiftLimits

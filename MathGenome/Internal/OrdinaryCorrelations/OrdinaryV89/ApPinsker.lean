import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApDivergence
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApPinsker
import Mathlib.Analysis.Convex.Deriv
import Batteries.Tactic.OpenPrivate

open scoped ENNReal

namespace OrdinaryV89

open private correctedTerm relativeEntropy_eq_sum_correctedTerm from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApDivergence

noncomputable abbrev chiSquareDivergence := @ApPinskerSpec.chiSquareDivergence

variable {α : Type*} {p q : α → ℝ}

private theorem sum_positive_difference (hp : IsProbabilityVector p) (hq : IsProbabilityVector q) :
    (∑' a, max (p a - q a) 0) = totalVariation p q := by
  have habs := summable_abs_sub_of_probabilityVectors hp hq
  have hsub := hp.summable.sub hq.summable
  have hsum : (∑' a, (p a - q a)) = 0 := by
    rw [hp.summable.tsum_sub hq.summable, hp.tsum_eq_one, hq.tsum_eq_one, sub_self]
  have h (a : α) : max (p a - q a) 0 = (|p a - q a| + (p a - q a)) / 2 := by
    rcases le_total 0 (p a - q a) with h | h
    · rw [max_eq_left h, abs_of_nonneg h]
      ring
    · rw [max_eq_right h, abs_of_nonpos h]
      ring
  simp only [totalVariation, ApEntropyDefsSpec.totalVariation, h, tsum_div_const,
    habs.tsum_add hsub, hsum, add_zero]

theorem totalVariation_attained {α : Type*} [Countable α] {p q : α → ℝ}
    (hp : IsProbabilityVector p) (hq : IsProbabilityVector q) :
    totalVariation p q =
      (∑' a : {a // q a ≤ p a}, p a) - (∑' a : {a // q a ≤ p a}, q a) := by
  classical
  let s : Set α := {a | q a ≤ p a}
  have hs : Summable (fun a : s => p a) := hp.summable.subtype s
  have ht : Summable (fun a : s => q a) := hq.summable.subtype s
  change totalVariation p q = (∑' a : s, p a) - (∑' a : s, q a)
  rw [← sum_positive_difference hp hq, ← hs.tsum_sub ht, tsum_subtype s (fun a => p a - q a)]
  apply tsum_congr
  intro a
  by_cases ha : q a ≤ p a
  · simp [s, Set.indicator, ha]
  · simp [s, Set.indicator, ha, max_eq_right (sub_nonpos.mpr (le_of_not_ge ha))]

private theorem signed_eventDiscrepancy_le (hp : IsProbabilityVector p)
    (hq : IsProbabilityVector q) (s : Set α) :
    (∑' a : s, p a) - (∑' a : s, q a) ≤ totalVariation p q := by
  classical
  have hs := hp.summable.sub hq.summable
  have hb : Summable (fun a => max (p a - q a) 0) :=
    (summable_abs_sub_of_probabilityVectors hp hq).of_nonneg_of_le
      (fun _ => le_max_right _ _) (fun _ => max_le (le_abs_self _) (abs_nonneg _))
  have hps : Summable (fun a : s => p a) := hp.summable.subtype s
  have hqs : Summable (fun a : s => q a) := hq.summable.subtype s
  rw [← sum_positive_difference hp hq, ← hps.tsum_sub hqs, tsum_subtype s (fun a => p a - q a)]
  exact (hs.indicator s).tsum_le_tsum (fun a => by
    by_cases ha : a ∈ s
    · simp [Set.indicator_of_mem ha]
    · simp [Set.indicator_of_notMem ha]) hb

theorem eventDiscrepancy_le_totalVariation {α : Type*} [Countable α] {p q : α → ℝ}
    (hp : IsProbabilityVector p) (hq : IsProbabilityVector q) (s : Set α) :
    |(∑' a : s, p a) - (∑' a : s, q a)| ≤ totalVariation p q := by
  have hsym : totalVariation q p = totalVariation p q := by
    unfold totalVariation ApEntropyDefsSpec.totalVariation
    simp only [abs_sub_comm (q _) (p _)]
  rw [abs_le]
  exact ⟨by have h := signed_eventDiscrepancy_le hq hp s; rw [hsym] at h; linarith,
    signed_eventDiscrepancy_le hp hq s⟩

theorem expectationDifference_le_two_totalVariation {α 𝕜 : Type*}
    [Countable α] [RCLike 𝕜] {p q : α → ℝ} (hp : IsProbabilityVector p) (hq : IsProbabilityVector q)
    (f : α → 𝕜) (hf : ∀ a, ‖f a‖ ≤ 1) :
    ‖(∑' a, p a • f a) - (∑' a, q a • f a)‖ ≤ 2 * totalVariation p q := by
  have hb (r : α → ℝ) (a : α) : ‖r a • f a‖ ≤ |r a| := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (hf a)
  have hps : Summable (fun a => p a • f a) := hp.summable.abs.of_norm_bounded (hb p)
  have hqs : Summable (fun a => q a • f a) := hq.summable.abs.of_norm_bounded (hb q)
  rw [← hps.tsum_sub hqs]
  simp only [← sub_smul]
  refine (tsum_of_norm_bounded (summable_abs_sub_of_probabilityVectors hp hq).hasSum
    (hb fun a => p a - q a)).trans_eq ?_
  unfold totalVariation ApEntropyDefsSpec.totalVariation
  ring

theorem relativeEntropy_le_chiSquare {α : Type*} [Countable α] {p q : α → ℝ}
    (hp : IsProbabilityVector p) (hq : IsProbabilityVector q) (h : Covers p q) :
    relativeEntropy p q ≤ chiSquareDivergence p q := by
  rw [relativeEntropy_eq_sum_correctedTerm hp hq h]
  apply ENNReal.tsum_le_tsum
  intro a
  apply ENNReal.ofReal_le_ofReal
  have hx := hp.1 a
  have hy := hq.1 a
  change correctedTerm (p a) (q a) ≤ (p a - q a)^2 / q a
  rcases hx.eq_or_lt with hx | hx
  · rw [← hx]
    simp only [correctedTerm, relativeEntropyTerm, ApEntropyDefsSpec.relativeEntropyTerm,
      zero_mul, zero_add, sub_zero, zero_sub, neg_sq]
    by_cases hz : q a = 0
    · simp [hz]
    · rw [sq, mul_div_cancel_right₀ _ hz]
  · have hy' := h a hx
    have hl := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hx hy')) hx.le
    unfold correctedTerm relativeEntropyTerm ApEntropyDefsSpec.relativeEntropyTerm
    calc
      _ ≤ p a * (p a / q a - 1) + q a - p a := by linarith
      _ = _ := by field_simp; ring

private theorem bool_false_eq {p : Bool → ℝ} (hp : IsProbabilityVector p) :
    p false = 1 - p true := by
  have h := hp.tsum_eq_one
  rw [tsum_fintype, Fintype.sum_bool] at h
  linarith

private theorem eq_zero_of_covered_zero {p q : α → ℝ} (hp : IsProbabilityVector p)
    (hc : Covers p q) {a : α} (h : q a = 0) : p a = 0 := by
  by_contra hh
  have := hc a (lt_of_le_of_ne (hp.1 a) (Ne.symm hh))
  linarith

private theorem bool_true_eq_of_degenerate {p q : Bool → ℝ}
    (hp : IsProbabilityVector p) (hq : IsProbabilityVector q) (hc : Covers p q)
    (h : q true = 0 ∨ q false = 0) : p true = q true := by
  rcases h with h | h
  · rw [h, eq_zero_of_covered_zero hp hc h]
  · have hpf := eq_zero_of_covered_zero hp hc h
    linarith [bool_false_eq hp, bool_false_eq hq]

theorem chiSquareDivergence_signs {p q : Bool → ℝ}
    (hp : IsProbabilityVector p) (hq : IsProbabilityVector q) (hc : Covers p q) :
    chiSquareDivergence p q =
      ENNReal.ofReal (((p true - p false) - (q true - q false))^2 /
        (1 - (q true - q false)^2)) := by
  by_cases h : q true = 0 ∨ q false = 0
  · have ht := bool_true_eq_of_degenerate hp hq hc h
    have hf : p false = q false := by rw [bool_false_eq hp, bool_false_eq hq, ht]
    simp [chiSquareDivergence, ApPinskerSpec.chiSquareDivergence, ht, hf]
  have hqt : 0 < q true := lt_of_le_of_ne (hq.1 true) (Ne.symm fun h' => h (.inl h'))
  have hqf : 0 < q false := lt_of_le_of_ne (hq.1 false) (Ne.symm fun h' => h (.inr h'))
  unfold chiSquareDivergence ApPinskerSpec.chiSquareDivergence
  rw [tsum_fintype, Fintype.sum_bool, ← ENNReal.ofReal_add
    (div_nonneg (sq_nonneg _) hqt.le) (div_nonneg (sq_nonneg _) hqf.le)]
  congr 1
  have hv : 1 - (q true - q false)^2 = 4 * q true * q false := by
    rw [bool_false_eq hq]
    ring
  rw [hv, bool_false_eq hp, bool_false_eq hq]
  have hqf' : 1 - q true ≠ 0 := by rw [← bool_false_eq hq]; exact hqf.ne'
  field_simp [hqt.ne', hqf']
  ring


private theorem term_eq_mul_log_sub {x y : ℝ} (hy : y ≠ 0) :
    relativeEntropyTerm x y = x * Real.log x - x * Real.log y := by
  by_cases hx : x = 0
  · simp [hx, relativeEntropyTerm, ApEntropyDefsSpec.relativeEntropyTerm]
  · unfold relativeEntropyTerm ApEntropyDefsSpec.relativeEntropyTerm
    rw [Real.log_div hx hy, mul_sub]

/-- Subtract the target quadratic from binary divergence. The resulting function
is convex on the closed unit interval, with value and derivative zero at the
reference parameter. -/
private theorem binary_lower {x y : ℝ} (hy : 0 < y) (hy₁ : y < 1)
    (hyx : y ≤ x) (hx₁ : x ≤ 1) :
    2 * (x - y)^2 ≤ relativeEntropyTerm x y + relativeEntropyTerm (1 - x) (1 - y) := by
  let F (t : ℝ) := t * Real.log t + (1 - t) * Real.log (1 - t) -
    t * Real.log y - (1 - t) * Real.log (1 - y) - 2 * (t - y)^2
  let G (t : ℝ) := Real.log t - Real.log (1 - t) -
    Real.log y + Real.log (1 - y) - 4 * (t - y)
  have hF : Continuous F := by
    have h₁ : Continuous (fun t : ℝ => (1 - t) * Real.log (1 - t)) :=
      Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
    exact (((Real.continuous_mul_log.add h₁).sub
      (continuous_id.mul continuous_const)).sub
      ((continuous_const.sub continuous_id).mul continuous_const)).sub
      (continuous_const.mul ((continuous_id.sub continuous_const).pow 2))
  have dF (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) : HasDerivAt F (G t) t := by
    have h₁ : 1 - t ≠ 0 := (sub_pos.mpr ht.2).ne'
    have ht₁ := (hasDerivAt_id t).const_sub 1
    have h₂ := (Real.hasDerivAt_mul_log h₁).comp t ht₁
    have h₃ := (((hasDerivAt_id t).sub_const y).pow 2).const_mul 2
    convert ((((Real.hasDerivAt_mul_log ht.1.ne').add h₂).sub
      ((hasDerivAt_id t).mul_const (Real.log y))).sub
      (ht₁.mul_const (Real.log (1 - y)))).sub h₃ using 1
    · rfl
    · dsimp [G, id]
      ring
  have dG (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
      HasDerivAt G (1/t + 1/(1-t) - 4) t := by
    have h₁ : 1 - t ≠ 0 := (sub_pos.mpr ht.2).ne'
    have ht₁ := (hasDerivAt_id t).const_sub 1
    convert ((((Real.hasDerivAt_log ht.1.ne').sub (ht₁.log h₁)).sub_const
      (Real.log y)).add_const (Real.log (1-y))).sub
      (((hasDerivAt_id t).sub_const y).const_mul 4) using 1
    · rfl
    · dsimp [id]
      ring
  have hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) F := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (f' := G)
      (f'' := fun t => 1/t + 1/(1-t) - 4) (convex_Icc _ _) hF.continuousOn ?_ ?_ ?_
    · rw [interior_Icc]
      exact fun t ht => (dF t ht).hasDerivWithinAt
    · rw [interior_Icc]
      exact fun t ht => (dG t ht).hasDerivWithinAt
    · rw [interior_Icc]
      intro t ht
      have ht₁ : 0 < 1 - t := sub_pos.mpr ht.2
      have he : 1/t + 1/(1-t) - 4 = (2*t-1)^2 / (t*(1-t)) := by
        field_simp [ht.1.ne', ht₁.ne']
        ring
      rw [he]
      exact div_nonneg (sq_nonneg _) (mul_nonneg ht.1.le ht₁.le)
  have hFy : F y = 0 := by dsimp [F]; ring
  have hG : G y = 0 := by dsimp [G]; ring
  have hnonneg : 0 ≤ F x := by
    rcases hyx.eq_or_lt with rfl | hlt
    · rw [hFy]
    have hd := dF y ⟨hy, hy₁⟩
    rw [hG] at hd
    have hs := hconv.le_slope_of_hasDerivAt ⟨hy.le, hy₁.le⟩ ⟨hy.le.trans hyx, hx₁⟩ hlt hd
    rw [slope_def_field, hFy, sub_zero] at hs
    simpa only [zero_mul] using (le_div_iff₀ (sub_pos.mpr hlt)).mp hs
  rw [term_eq_mul_log_sub hy.ne', term_eq_mul_log_sub (sub_pos.mpr hy₁).ne']
  dsimp [F] at hnonneg
  linarith

private theorem binary_pinsker {p q : Bool → ℝ}
    (hp : IsProbabilityVector p) (hq : IsProbabilityVector q) (h : q true ≤ p true) :
    ENNReal.ofReal (2 * (p true - q true)^2) ≤ relativeEntropy p q := by
  classical
  by_cases hc : Covers p q
  · by_cases hd : q true = 0 ∨ q false = 0
    · simp [bool_true_eq_of_degenerate hp hq hc hd]
    rw [relativeEntropy_eq_sum_correctedTerm hp hq hc, tsum_fintype, Fintype.sum_bool]
    have hy : 0 < q true := lt_of_le_of_ne (hq.1 true) (Ne.symm fun he => hd (.inl he))
    have hqf : 0 < q false := lt_of_le_of_ne (hq.1 false) (Ne.symm fun he => hd (.inr he))
    have hq₁ : q true < 1 := by linarith [bool_false_eq hq]
    have hp₁ : p true ≤ 1 := by linarith [bool_false_eq hp, hp.1 false]
    have hb := binary_lower hy hq₁ h hp₁
    rw [← bool_false_eq hp, ← bool_false_eq hq] at hb
    have hsum : correctedTerm (p true) (q true) + correctedTerm (p false) (q false) =
        relativeEntropyTerm (p true) (q true) + relativeEntropyTerm (p false) (q false) := by
      unfold correctedTerm
      linarith [bool_false_eq hp, bool_false_eq hq]
    exact (ENNReal.ofReal_le_ofReal (hb.trans_eq hsum.symm)).trans ENNReal.ofReal_add_le
  · simp [relativeEntropy, ApEntropyDefsSpec.relativeEntropy, hc]

theorem pinsker {α : Type*} [Countable α] {p q : α → ℝ} (hp : IsProbabilityVector p) (hq : IsProbabilityVector q) :
    ENNReal.ofReal (2 * totalVariation p q ^ 2) ≤ relativeEntropy p q := by
  classical
  let f (a : α) : Bool := decide (q a ≤ p a)
  have hs (r : α → ℝ) : mergeLetters f r true = ∑' a : {a // q a ≤ p a}, r a := by
    have he : {a | f a = true} = {a | q a ≤ p a} := by
      ext a
      simp [f]
    change (∑' a : ({a | f a = true} : Set α), r a) = _
    rw [he]
    rfl
  have ha : totalVariation p q = mergeLetters f p true - mergeLetters f q true := by
    rw [hs, hs, totalVariation_attained hp hq]
  have hnonneg : 0 ≤ totalVariation p q := by
    exact div_nonneg (tsum_nonneg fun _ => abs_nonneg _) (by norm_num)
  have hm : mergeLetters f q true ≤ mergeLetters f p true := sub_nonneg.mp (ha ▸ hnonneg)
  rw [ha]
  exact (binary_pinsker (mergeLetters_isProbabilityVector f hp)
    (mergeLetters_isProbabilityVector f hq) hm).trans (relativeEntropy_mergeLetters_le f hp hq)

theorem expectationDifference_sq_le_two_relativeEntropy {α 𝕜 : Type*}
    [Countable α] [RCLike 𝕜] {p q : α → ℝ} (hp : IsProbabilityVector p) (hq : IsProbabilityVector q)
    (f : α → 𝕜) (hf : ∀ a, ‖f a‖ ≤ 1) :
    ENNReal.ofReal (‖(∑' a, p a • f a) - (∑' a, q a • f a)‖ ^ 2) ≤
      2 * relativeEntropy p q := by
  have h := expectationDifference_le_two_totalVariation hp hq f hf
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
  refine (ENNReal.ofReal_le_ofReal hsq).trans ?_
  rw [show (2 * totalVariation p q)^2 = 2 * (2 * totalVariation p q ^ 2) by ring,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_cast
  gcongr
  exact pinsker hp hq

end OrdinaryV89

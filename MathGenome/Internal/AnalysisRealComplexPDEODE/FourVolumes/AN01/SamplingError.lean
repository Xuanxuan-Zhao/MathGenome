import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.LittlewoodData
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace FourVolumes.AN01.Littlewood
open Finset

private lemma countIndices (s : Finset ℕ) (a c : ℝ) (hac : a ≤ c)
    (hs : ∀ k ∈ s, a ≤ ((k + 1 : ℕ) : ℝ) ∧ ((k + 1 : ℕ) : ℝ) ≤ c) :
    (#s : ℝ) ≤ c - a + 1 := by
  rcases s.eq_empty_or_nonempty with he | h
  · simp only [he, card_empty, Nat.cast_zero]
    linarith
  have hsub : s ⊆ Icc (s.min' h) (s.max' h) :=
    fun k hk => mem_Icc.mpr ⟨min'_le _ _ hk, le_max' _ _ hk⟩
  have hc := card_le_card hsub
  rw [Nat.card_Icc] at hc
  have hm := min'_le s _ (max'_mem s h)
  have hr : (#s : ℝ) ≤ ((s.max' h + 1 - s.min' h : ℕ) : ℝ) := by exact_mod_cast hc
  rw [Nat.cast_sub (by omega)] at hr
  have hl := (hs _ (min'_mem s h)).1
  have hu := (hs _ (max'_mem s h)).2
  push_cast at hr hl hu
  linarith

variable (N : {N : ℕ // 0 < N})

private lemma sample_pos (k : ℕ) : 0 < t k N := Real.exp_pos _

private lemma smoothBound (k : ℕ) :
    t (k+1) N * (1 - t (k+1) N) / ((k+1 : ℕ) : ℝ) ≤ t k N - t (k+1) N := by
  have hN : 0 < (N.val : ℝ) := Nat.cast_pos.mpr N.property
  have hk : 0 < ((k+1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have h₁ : 1 - t (k+1) N ≤ ((k+1 : ℕ) : ℝ) / N.val := by
    unfold t Specs.FourVolumes.AN01.Littlewood.t
    rw [neg_div]
    linarith [Real.add_one_le_exp (-(((k+1 : ℕ) : ℝ) / N.val))]
  have he : t (k+1) N * Real.exp (1 / (N.val : ℝ)) = t k N := by
    unfold t Specs.FourVolumes.AN01.Littlewood.t
    rw [← Real.exp_add, Nat.cast_add, Nat.cast_one]
    congr 1
    ring
  calc
    _ ≤ t (k+1) N * (((k+1 : ℕ) : ℝ) / N.val) / ((k+1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (sample_pos N _).le) hk.le
    _ = t (k+1) N * (1 / (N.val : ℝ)) := by field_simp
    _ ≤ _ := by
      linarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1 / (N.val : ℝ)))
        (sample_pos N (k+1)).le]
theorem samplingError :
  ∀ (δ η : ℝ), 0 < δ → δ < min b (1 - b) → 0 < η →
  ∀ P : Polynomial ℝ,
    (∀ x ∈ Set.Icc (0 : ℝ) 1, |P.eval x - H x| ≤
      (if b - δ ≤ x ∧ x ≤ b + δ then 1 else 0) + 2 * η * x * (1 - x)) →
  ∀ N : {N : ℕ // 0 < N},
    let α := -Real.log (b + δ)
    let β := -Real.log (b - δ)
    0 < α ∧ ∃ h : Summable (errorTerm P N),
      E P N h ≤ (β - α) / α + 1 / (α * N.val) + 2 * η := by
  intro δ η hδ hd hη P hP N
  dsimp only
  let α := -Real.log (b + δ)
  let β := -Real.log (b - δ)
  have hN : 0 < (N.val : ℝ) := Nat.cast_pos.mpr N.property
  obtain ⟨hd₁, hd₂⟩ := lt_min_iff.mp hd
  have hm : 0 < b - δ := by linarith
  have hp : 0 < b + δ := by linarith
  have ha : 0 < α := neg_pos.mpr (Real.log_neg hp (by linarith))
  have hab : α ≤ β := neg_le_neg (Real.log_le_log hm (by linarith))
  have han := mul_pos ha hN
  let W (k : ℕ) := b - δ ≤ t (k+1) N ∧ t (k+1) N ≤ b + δ
  have hw (k : ℕ) (h : W k) :
      α * N.val ≤ ((k+1 : ℕ) : ℝ) ∧ ((k+1 : ℕ) : ℝ) ≤ β * N.val := by
    have hl := Real.log_le_log hm h.1
    have hu := Real.log_le_log (sample_pos N _) h.2
    unfold t Specs.FourVolumes.AN01.Littlewood.t at hl hu
    rw [Real.log_exp, le_div_iff₀ hN] at hl
    rw [Real.log_exp, div_le_iff₀ hN] at hu
    unfold α β
    constructor <;> linarith
  refine ⟨ha, ?_⟩
  have hn (k : ℕ) : 0 ≤ errorTerm P N k :=
    div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
  have hb (m : ℕ) : ∑ k ∈ range m, errorTerm P N k ≤
      (β - α) / α + 1 / (α * N.val) + 2 * η := by
    let : DecidablePred W := fun k => Classical.propDecidable _
    calc
      _ ≤ ∑ k ∈ range m, ((if W k then 1 / (α * N.val) else 0) +
            2 * η * (t k N - t (k+1) N)) := by
        apply sum_le_sum
        intro k _
        have ht : t (k+1) N ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr (Nat.cast_nonneg _)) hN.le)
        have he := div_le_div_of_nonneg_right
          (hP (t (k+1) N) ⟨(sample_pos N _).le, ht⟩)
          (Nat.cast_nonneg (α := ℝ) (k+1))
        rw [add_div, mul_assoc (2 * η), mul_div_assoc] at he
        apply he.trans
        apply add_le_add
        · by_cases h : W k
          · have hlow := (hw k h).1
            unfold W at h ⊢
            simp only [h]
            exact one_div_le_one_div_of_le han hlow
          · unfold W at h ⊢
            simp only [h, ↓reduceIte, zero_div, le_refl]
        · exact mul_le_mul_of_nonneg_left (smoothBound N k) (by positivity)
      _ ≤ _ := by
        rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, ← mul_sum,
          sum_range_sub' (fun i => t i N)]
        apply add_le_add
        · have hc := countIndices ((range m).filter W) _ _
            (mul_le_mul_of_nonneg_right hab hN.le)
            (fun k hk => hw k (mem_filter.mp hk).2)
          apply (mul_le_mul_of_nonneg_right hc (one_div_nonneg.mpr han.le)).trans
          exact le_of_eq (by field_simp)
        · have hz : t 0 N = 1 := by simp [t, Specs.FourVolumes.AN01.Littlewood.t]
          rw [hz]
          exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (sample_pos N m).le)
  exact ⟨summable_of_sum_range_le hn hb, Real.tsum_le_of_sum_range_le hn hb⟩

end FourVolumes.AN01.Littlewood

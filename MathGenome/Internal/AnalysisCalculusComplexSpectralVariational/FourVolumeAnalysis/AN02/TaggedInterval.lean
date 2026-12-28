import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open Set Finset

namespace FourVolumeAnalysis.AN02

/-- Only the first n+1 nodes and n tags matter. Bounding every cell width
is the mesh condition. Repeated nodes are harmless. -/
theorem taggedIntervalLimit :
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {a b : ℝ} (_hab : a < b) (v : ℝ → F) (_hv : ContinuousOn v (Icc a b))
    (ε : ℝ), 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (n : ℕ) (p tag : ℕ → ℝ), p 0 = a → p n = b → MonotoneOn p (Set.Iic n) →
      (∀ i < n, p (i+1) - p i < δ) →
      (∀ i < n, tag i ∈ Icc (p i) (p (i+1))) →
      ‖(∑ i ∈ range n, (p (i+1) - p i) • v (tag i)) - (∫ x in a..b, v x)‖ < ε ∧
      (∑ i ∈ range n, ‖∫ x in p i..p (i+1), v (tag i) - v x‖) < ε := by
  intro F _ _ _ a b hab v hv ε hε
  let C := (ε / 2) / (b - a)
  have hlen := sub_pos.mpr hab
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hv) C (div_pos (half_pos hε) hlen)
  refine ⟨δ, hδ, ?_⟩
  intro n p tag ha hb hp mesh tags
  have cell (i : ℕ) (hi : i < n) : p i ≤ p (i+1) :=
    hp (show i ≤ n from hi.le) (show i+1 ≤ n from hi) (Nat.le_succ i)
  have inside (i : ℕ) (hi : i < n) : Set.Icc (p i) (p (i+1)) ⊆ Set.Icc a b := by
    rw [← ha, ← hb]
    exact Icc_subset_Icc (hp (Nat.zero_le n) hi.le (Nat.zero_le i))
      (hp (show i+1 ≤ n from hi) (show n ≤ n from le_rfl) hi)
  have hint (i : ℕ) (hi : i < n) :
      IntervalIntegrable v MeasureTheory.volume (p i) (p (i+1)) :=
    (hv.mono (inside i hi)).intervalIntegrable_of_Icc (cell i hi)
  let err := fun i => ∫ x in p i..p (i+1), v (tag i) - v x
  have bound : (∑ i ∈ range n, ‖err i‖) < ε := by
    calc
      _ ≤ ∑ i ∈ range n, C * (p (i+1) - p i) := by
        apply sum_le_sum
        intro i hi
        have h := mem_range.mp hi
        rw [← abs_of_nonneg (sub_nonneg.mpr (cell i h))]
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro x hx
        rw [uIoc_of_le (cell i h)] at hx
        have ht := tags i h
        rw [← dist_eq_norm]
        apply le_of_lt
        apply hclose _ (inside i h ht) _ (inside i h ⟨hx.1.le, hx.2⟩)
        rw [Real.dist_eq]
        exact lt_of_le_of_lt (abs_sub_le_iff.mpr
          ⟨sub_le_sub ht.2 hx.1.le, sub_le_sub hx.2 ht.1⟩) (mesh i h)
      _ = ε / 2 := by
        rw [← Finset.mul_sum, sum_range_sub, ha, hb]
        exact div_mul_cancel₀ _ hlen.ne'
      _ < ε := half_lt_self hε
  refine ⟨?_, bound⟩
  have total := intervalIntegral.sum_integral_adjacent_intervals hint
  rw [ha, hb] at total
  rw [← total, ← sum_sub_distrib]
  apply lt_of_le_of_lt (norm_sum_le _ _)
  apply lt_of_le_of_lt _ bound
  apply sum_le_sum
  intro i hi
  dsimp only [err]
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hint i (mem_range.mp hi)),
    intervalIntegral.integral_const]

end FourVolumeAnalysis.AN02

import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.BoundaryOne
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open Filter Topology Complex Finset

namespace JointExpansions.AN14

private lemma near_one (s : ℂ) :
    ∃ k : ℕ, 0 < k ∧ ∀ x : ℝ, 0 ≤ x → x ≤ 1 / (k : ℝ) →
      1 / 2 ≤ (((↑(1 + x : ℝ) : ℂ) ^ s)).re := by
  have hc : ContinuousAt (fun t : ℝ => ((t : ℂ) ^ s).re) 1 :=
    continuous_re.continuousAt.comp
      (continuous_ofReal.continuousAt.cpow continuousAt_const (by simp))
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp hc (1/2) (by norm_num)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  refine ⟨m + 1, Nat.succ_pos _, ?_⟩
  intro x hx hx'
  push_cast at hx'
  have h := hd (x := 1 + x) (by simpa [Real.dist_eq, abs_of_nonneg hx] using hx'.trans_lt hm)
  simp only [Real.dist_eq, ofReal_one, one_cpow, one_re] at h
  linarith [(abs_lt.mp h).1]

-- Extract the common power of the left endpoint. All remaining terms
-- have real part at least 1/2 on this multiplicative interval.
private lemma block_bound (s : ℂ) (hs : -1 ≤ s.re) (k n : ℕ)
    (hk : 0 < k) (hn : 0 < n)
    (h : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / (k : ℝ) →
      1 / 2 ≤ ((↑(1 + x : ℝ) : ℂ) ^ s).re) :
    1 / (2 * (k : ℝ)) ≤
      ‖∑ i ∈ range n, (((k * n + i : ℕ) : ℂ) + 1) ^ s‖ := by
  let a : ℝ := (k : ℝ) * n
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have ha : 0 < a := mul_pos hk' hn'
  have ha1 : 1 ≤ a := by
    dsimp [a]
    exact_mod_cast (show 1 ≤ k * n from Nat.mul_pos hk hn)
  let f (i : ℕ) := ((↑(1 + ((i : ℝ) + 1) / a : ℝ) : ℂ) ^ s)
  have he : (∑ i ∈ range n, (((k * n + i : ℕ) : ℂ) + 1) ^ s) =
      (a : ℂ) ^ s * ∑ i ∈ range n, f i := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    dsimp [f]
    rw [← mul_cpow_ofReal_nonneg ha.le (by positivity), ← ofReal_mul,
      mul_add, mul_one, mul_div_cancel₀ _ ha.ne']
    dsimp [a]
    push_cast
    rw [add_assoc]
  have hb : (n : ℝ) * (1 / 2) ≤ ‖∑ i ∈ range n, f i‖ := by
    apply le_trans _ (re_le_norm _)
    rw [re_sum]
    calc
      _ = ∑ _i ∈ range n, (1 / 2 : ℝ) := by simp
      _ ≤ _ := by
        refine sum_le_sum fun i hi => h _ (by positivity) ?_
        have hi' : (i : ℝ) + 1 ≤ n := by exact_mod_cast mem_range.mp hi
        dsimp [a]
        field_simp
        exact hi'
  rw [he, norm_mul, norm_cpow_eq_rpow_re_of_pos ha]
  calc
    _ = a ^ (-1 : ℝ) * ((n : ℝ) * (1 / 2)) := by
      rw [Real.rpow_neg_one]
      dsimp [a]
      field_simp
    _ ≤ _ := mul_le_mul (Real.rpow_le_rpow_of_exponent_le ha1 hs) hb
      (by positivity) (by positivity)

/-- The model series at the boundary point 1 fails to converge even
in the ordinary order of summation. -/
theorem boundaryOne (σ : ℂ) (_hlo : -1 < σ.re) (hhi : σ.re ≤ 0) (L : ℂ) :
    ¬ Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, ((n : ℂ) + 1) ^ (-1 - σ))
      atTop (𝓝 L) := by
  intro hlim
  obtain ⟨k, hk, h⟩ := near_one (-1 - σ)
  have ht : Tendsto (fun n : ℕ => k * n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hk) tendsto_id
  have hu : Tendsto (fun n : ℕ => k * n + n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right (k * n) n) ht
  have hd := (hlim.comp hu).sub (hlim.comp ht)
  rw [sub_self] at hd
  have he := Metric.tendsto_nhds.mp hd (1 / (2 * (k : ℝ))) (by positivity)
  obtain ⟨n, hn, hsmall⟩ := ((eventually_gt_atTop (0 : ℕ)).and he).exists
  simp only [Function.comp_apply, dist_zero_right, sum_range_add, add_sub_cancel_left] at hsmall
  have hs : -1 ≤ (-1 - σ).re := by simp [hhi]
  exact (block_bound _ hs k n hk hn h).not_gt hsmall

end JointExpansions.AN14

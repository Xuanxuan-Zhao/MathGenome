import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.SeparateLipschitz
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.D01_QC_DEF
import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace FourVolumeAnalysis.AN17.IsRankOneConvex

variable {m n : ℕ} [NeZero m] [NeZero n] {f : Gradient m n → ℝ}
  {C : Gradient m n} {R M : ℝ}

private lemma entry_le (hf : IsRankOneConvex f) (hR : 0 < R)
    (ho : ∀ X ∈ coordinateBox C R, ∀ Y ∈ coordinateBox C R, f X - f Y ≤ M)
    (A : Gradient m n) (hA : A ∈ coordinateBox C (R / 2))
    (B : Gradient m n) (i : Fin m × Fin n) (h : ∀ j, j ≠ i → A j = B j) :
    f A - f B ≤ 2 / R * M * |A i - B i| := by
  by_cases he : A i = B i
  · have : A = B := by
      ext j
      exact if hj : j = i then hj.symm ▸ he else h j hj
    simp [this]
  let s : ℝ := if B i ≤ A i then 1 else -1
  let a : State m := WithLp.toLp 2 fun k => if k = i.1 then s else 0
  let b : State n := WithLp.toLp 2 fun k => if k = i.2 then 1 else 0
  let L : ℝ → Gradient m n := fun t => A + t • rankOne a b
  have Li (t : ℝ) : L t i = A i + t * s := by
    simp [L, rankOne, a, b]
  have Lj (t : ℝ) (j) (hj : j ≠ i) : L t j = A j := by
    by_cases h1 : j.1 = i.1
    · have h2 : j.2 ≠ i.2 := fun e => hj (Prod.ext h1 e)
      simp [L, rankOne, a, b, h2]
    · simp [L, rankOne, a, b, h1]
  have hB : L (-|A i - B i|) = B := by
    ext j
    by_cases hj : j = i
    · subst j
      rw [Li]
      by_cases hl : B i ≤ A i
      · simp [s, hl, abs_of_nonneg (sub_nonneg.mpr hl)]
      · simp [s, hl, abs_of_neg (sub_neg.mpr (lt_of_not_ge hl))]
    · exact (Lj _ j hj).trans (h j hj)
  have hL : L (R / 2) ∈ coordinateBox C R := by
    intro j
    have H := abs_le.mp (hA j)
    by_cases hj : j = i
    · subst j
      rw [Li, abs_le]
      unfold s
      split <;> constructor <;> linarith
    · rw [Lj _ j hj]
      exact (hA j).trans (by linarith)
  have h0 : L 0 = A := by simp [L]
  have hd := abs_pos.mpr (sub_ne_zero.mpr he)
  have hc : ConvexOn ℝ Set.univ (fun t => f (L t)) := hf.2 A a b
  have hs := hc.slope_mono_adjacent (Set.mem_univ _) (Set.mem_univ _)
    (neg_lt_zero.mpr hd) (half_pos hR)
  simp only [h0, hB, zero_sub, neg_neg, sub_zero] at hs
  apply (div_le_iff₀ hd).mp
  refine hs.trans ?_
  rw [div_le_iff₀ (half_pos hR)]
  convert ho _ hL A (fun j => (hA j).trans (by linarith)) using 1
  field_simp

private lemma telescope (hf : IsRankOneConvex f) (hR : 0 < R)
    (ho : ∀ X ∈ coordinateBox C R, ∀ Y ∈ coordinateBox C R, f X - f Y ≤ M)
    (A : Gradient m n) (hA : A ∈ coordinateBox C (R / 2))
    (B : Gradient m n) (hB : B ∈ coordinateBox C (R / 2)) :
    f A - f B ≤ 2 / R * M * ∑ i, |A i - B i| := by
  let X (s : Finset (Fin m × Fin n)) : Gradient m n :=
    WithLp.toLp 2 fun i => if i ∈ s then A i else B i
  have hx (s) : X s ∈ coordinateBox C (R / 2) := by
    intro i
    change |(if i ∈ s then A i else B i) - C i| ≤ R / 2
    split
    · exact hA i
    · exact hB i
  have aux (s : Finset (Fin m × Fin n)) :
      f (X s) - f B ≤ 2 / R * M * ∑ i ∈ s, |A i - B i| := by
    induction s using Finset.induction_on with
    | empty =>
      have e : X ∅ = B := by ext j; simp [X]
      simp [e]
    | @insert i s hi ih =>
      have H := entry_le hf hR ho _ (hx (insert i s)) (X s) i
        (fun j hj => by simp [X, hj])
      have e₁ : X (insert i s) i = A i := by simp [X]
      have e₂ : X s i = B i := by simp [X, hi]
      rw [e₁, e₂] at H
      rw [Finset.sum_insert hi, mul_add]
      linarith only [H, ih]
  have e : X Finset.univ = A := by ext j; simp [X]
  simpa only [e] using aux Finset.univ

theorem abs_sub_le_on_halfBox (hf : IsRankOneConvex f) {C : Gradient m n} {R M : ℝ}
    (hR : 0 < R)
    (ho : ∀ X ∈ coordinateBox C R, ∀ Y ∈ coordinateBox C R, f X - f Y ≤ M)
    (A : Gradient m n) (hA : A ∈ coordinateBox C (R / 2))
    (B : Gradient m n) (hB : B ∈ coordinateBox C (R / 2)) :
    |f A - f B| ≤ 2 / R * M * ∑ i, |A i - B i| := by
  refine abs_le.mpr ⟨?_, telescope hf hR ho A hA B hB⟩
  rw [neg_le, neg_sub]
  simpa only [abs_sub_comm (B _) (A _)] using telescope hf hR ho B hB A hA

theorem locallyLipschitz (hf : IsRankOneConvex f)
    (hb : ∀ (C : Gradient m n) (R : ℝ), 0 < R →
      ∃ K : ℝ, ∀ A ∈ coordinateBox C R, |f A| ≤ K) :
    LocallyLipschitz f := by
  intro C
  obtain ⟨K, hK⟩ := hb C 2 (by norm_num)
  have hk : 0 ≤ K := (abs_nonneg _).trans (hK C (by intro i; simp))
  have ho : ∀ X ∈ coordinateBox C 2, ∀ Y ∈ coordinateBox C 2, f X - f Y ≤ 2 * K := by
    intro X hX Y hY
    linarith [(abs_le.mp (hK X hX)).2, (abs_le.mp (hK Y hY)).1]
  let N := Fintype.card (Fin m × Fin n)
  refine ⟨⟨2 * K * N, by positivity⟩, coordinateBox C (2 / 2), ?_,
    LipschitzOnWith.of_dist_le_mul ?_⟩
  · apply Filter.mem_of_superset (Metric.ball_mem_nhds C (show (0 : ℝ) < 2 / 2 by norm_num))
    intro X hX i
    rw [← Real.dist_eq]
    exact (PiLp.dist_apply_le X C i).trans (Metric.mem_ball.mp hX).le
  intro A hA B hB
  rw [Real.dist_eq]
  refine (hf.abs_sub_le_on_halfBox (by norm_num) ho A hA B hB).trans ?_
  rw [div_self (by norm_num : (2 : ℝ) ≠ 0), one_mul]
  change _ ≤ 2 * K * (N : ℝ) * dist A B
  rw [mul_assoc (2 * K)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ _i : Fin m × Fin n, dist A B := Finset.sum_le_sum fun i _ => by
      rw [← Real.dist_eq]
      exact PiLp.dist_apply_le A B i
    _ = _ := by simp [N]

end FourVolumeAnalysis.AN17.IsRankOneConvex

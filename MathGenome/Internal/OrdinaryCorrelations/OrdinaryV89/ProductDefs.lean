import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ProductDefs
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ArithDefs

open scoped BigOperators

namespace OrdinaryV89

namespace ProductDefs

noncomputable section

abbrev J.{u} := OrdinaryV89.J.{u}
abbrev WordFamily := OrdinaryV89.WordFamily
abbrev LowCoveringGrowth := OrdinaryV89.LowCoveringGrowth
abbrev wordCorrelation := @OrdinaryV89.wordCorrelation
abbrev wordPrefixAverage := @OrdinaryV89.wordPrefixAverage
abbrev WordCancellation := OrdinaryV89.WordCancellation
abbrev N := OrdinaryV89.N

end
end ProductDefs

theorem affineProduct_oneBounded {k : ℕ} {b : ArithmeticSequence}
    (F : MixedAffineFamily b k) (n : ℤ) : ‖affineProduct F.forms F.factors n‖ ≤ 1 := by
  calc
    ‖affineProduct F.forms F.factors n‖ ≤
        ∏ i, ‖zeroExtend (F.factors i) ((F.forms i).eval n)‖ := Finset.norm_prod_le _ _
    _ ≤ ∏ _i : Fin k, (1 : ℝ) :=
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ =>
        zeroExtend_mem_K (F.factors i) (F.oneBounded i) _
    _ = 1 := by simp

private theorem norm_wordCorrelation_le_one (B : ArithmeticSequence) (hB : OneBounded B)
    {m : ℕ} {w : BlockIndex m → ℂ} (hw : ∀ t, w t ∈ K) {n : ℕ} (hn : 0 < n) :
    ‖wordCorrelation B n w‖ ≤ 1 := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp [wordCorrelation]
  rw [wordCorrelation, norm_div, Complex.norm_natCast]
  apply (div_le_iff₀ (Nat.cast_pos.mpr hm)).2
  rw [one_mul]
  calc
    ‖∑ t : BlockIndex m, B (n + t.val) * w t‖ ≤
        ∑ t : BlockIndex m, ‖B (n + t.val) * w t‖ := norm_sum_le _ _
    _ ≤ ∑ _t : BlockIndex m, (1 : ℝ) := by
      refine Finset.sum_le_sum fun t _ => ?_
      rw [norm_mul]
      calc
        ‖B (n + t.val)‖ * ‖w t‖ ≤ 1 * ‖w t‖ :=
          mul_le_mul_of_nonneg_right (hB _ (Nat.lt_of_lt_of_le hn (Nat.le_add_right _ _)))
            (norm_nonneg _)
        _ ≤ 1 := by rw [one_mul]; exact hw t
    _ = m := by simp

theorem wordPrefixAverage_mem_Icc (B : ArithmeticSequence) (hB : OneBounded B)
    {m : ℕ} (W : Set (BlockIndex m → ℂ)) (hW : ∀ w ∈ W, ∀ t, w t ∈ K)
    (P : ℕ) : wordPrefixAverage B W P ∈ Set.Icc (0 : ℝ) 1 := by
  have hsup (n : ℕ) (hn : 0 < n) :
      (⨆ w : W, ‖wordCorrelation B n w.val‖) ∈ Set.Icc (0 : ℝ) 1 := by
    by_cases h : Nonempty W
    · let _ : Nonempty W := h
      have hle (w : W) : ‖wordCorrelation B n w.val‖ ≤ 1 :=
        norm_wordCorrelation_le_one B hB (hW w.val w.property) hn
      obtain ⟨w⟩ := h
      exact ⟨(norm_nonneg _).trans (le_ciSup ⟨1, Set.forall_mem_range.mpr hle⟩ w), ciSup_le hle⟩
    · let _ : IsEmpty W := not_nonempty_iff.mp h
      simp [Real.sSup_empty]
  rcases P.eq_zero_or_pos with rfl | hP
  · simp [wordPrefixAverage]
  unfold wordPrefixAverage
  have hn {n : ℕ} (h : n ∈ LocalUniformity.initialSegment P) : 0 < n :=
    (Finset.mem_Icc.mp h).1
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun n h => (hsup n (hn h)).1) (Nat.cast_nonneg _)
  · apply (div_le_iff₀ (Nat.cast_pos.mpr hP)).2
    rw [one_mul]
    calc
      (∑ n ∈ LocalUniformity.initialSegment P, ⨆ w : W, ‖wordCorrelation B n w.val‖) ≤
          ∑ _n ∈ LocalUniformity.initialSegment P, (1 : ℝ) :=
        Finset.sum_le_sum fun n h => (hsup n (hn h)).2
      _ = P := by simp [LocalUniformity.initialSegment]

end OrdinaryV89

import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.PeanoBox

open Set Metric
namespace FourVolumes.EQ02

/-- A bounded scalar field admits a solution on the entire closed strip,
including when the datum is prescribed at the final time. -/
theorem bounded_strip {f : ℝ → ℝ → ℝ} {a b s ξ M : ℝ}
    (hab : a < b) (hs : s ∈ Icc a b)
    (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ))
    (bound : ∀ p ∈ (Icc a b ×ˢ (univ : Set ℝ)), ‖f p.1 p.2‖ ≤ M) :
    ∃ x, ClassicalIVP (Icc a b ×ˢ univ) f (Icc a b) x s ξ := by
  let c := fun t : ℝ => max a (min t b)
  have cm (t : ℝ) : c t ∈ Icc a b :=
    ⟨le_max_left _ _, max_le hab.le (min_le_right _ _)⟩
  have ce (t : ℝ) (ht : t ∈ Icc a b) : c t = t := by
    simp only [c, min_eq_left ht.2, max_eq_right ht.1]
  let g := fun t y => f (c t) y
  have cg : Continuous (Function.uncurry g) := by
    have cp : Continuous (fun p : ℝ × ℝ => (c p.1, p.2)) :=
      (continuous_const.max (continuous_fst.min continuous_const)).prodMk continuous_snd
    exact hf.comp_continuous cp (fun p => ⟨cm p.1, mem_univ _⟩)
  let d := b - a
  have hd : 0 < d := sub_pos.mpr hab
  have hm : 0 ≤ M := (norm_nonneg _).trans (bound (s, ξ) ⟨hs, mem_univ _⟩)
  have hr : 0 < M * d + 1 := add_pos_of_nonneg_of_pos (mul_nonneg hm hd.le) one_pos
  obtain ⟨x, ⟨_, _, hx, _, dx⟩, _, ex⟩ :=
    peano_box (s := s) (ξ := ξ) (f := g) (M := M) hd hr hd le_rfl
      (le_add_of_nonneg_right zero_le_one) cg.continuousOn
      (fun p _ => bound (c p.1, p.2) ⟨cm _, mem_univ _⟩)
  have sub : Icc a b ⊆ Icc (s-d) (s+d) := by
    apply Icc_subset_Icc <;> dsimp [d] <;> linarith [hs.1, hs.2]
  have graph : GraphIn (Icc a b ×ˢ univ) (Icc a b) x :=
    fun _ ht => ⟨ht, mem_univ _⟩
  refine ⟨x, ⟨⟨ordConnected_Icc, a, left_mem_Icc.mpr hab.le,
    b, right_mem_Icc.mpr hab.le, hab.ne⟩, graph, hx.mono sub,
    hf.comp (continuousOn_id.prodMk (hx.mono sub)) graph, ?_⟩, hs, ex⟩
  intro t ht
  simpa only [g, ce t ht] using (dx t (sub ht)).mono sub

end FourVolumes.EQ02

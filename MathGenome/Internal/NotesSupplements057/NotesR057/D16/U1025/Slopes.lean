import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D16.U1025.Slopes
import Mathlib.Algebra.Order.Chebyshev

/-! R057-D16-1025. Convex comparison via one-sided derivatives. -/
namespace NotesR057.D16.U1025
open Set Finset

theorem right_supports : Spec.RightSupports := by
  intro F hm hc
  have hi (x : ℝ) : x ∈ interior (univ : Set ℝ) := by simp
  refine ⟨fun x => (hm.monotoneOn (Ioi x)).derivWithin_nonneg,
    fun x y h => hc.monotoneOn_rightDeriv (hi x) (hi y) h, ?_⟩
  intro x y
  rcases lt_trichotomy x y with h | rfl | h
  · have hs := hc.rightDeriv_le_slope_of_mem_interior (hi x) (mem_univ y) h
    rw [slope_def_field] at hs
    exact (le_sub_iff_add_le'.mp ((le_div_iff₀ (sub_pos.mpr h)).mp hs))
  · simp
  · have hs := (hc.slope_le_leftDeriv_of_mem_interior (mem_univ y) (hi x) h).trans
      (hc.leftDeriv_le_rightDeriv_of_mem_interior (hi x))
    rw [slope_def_field] at hs
    have he := (div_le_iff₀ (sub_pos.mpr h)).mp hs
    rw [← neg_sub x y, mul_neg, ← sub_eq_add_neg]
    exact sub_le_comm.mp he

theorem convex_sum_of_prefix_sums : Spec.ConvexSumOfPrefixSums := by
  intro n a b ha hab F hm hc
  obtain ⟨hn, hd, hs⟩ := right_supports F hm hc
  let w := fun i => derivWithin F (Ioi (a i)) (a i)
  have hw := sum_mul_le_sum_mul_of_sum_range_le hab (g := w)
    (fun i => hn (a i)) (fun _ hi _ hj hij => hd (ha hi hj hij))
  have hsum : ∑ i ∈ Finset.range n, (F (a i) + w i * (b i - a i)) ≤
      ∑ i ∈ Finset.range n, F (b i) := sum_le_sum fun i _ => hs (a i) (b i)
  simp only [mul_comm (w _), sub_mul, sum_add_distrib, sum_sub_distrib] at hsum
  exact le_trans (le_add_of_nonneg_right (sub_nonneg.mpr hw)) hsum

theorem positive_part_example : Spec.PositivePartExample := by
  let F := fun t : ℝ => max 0 t
  refine ⟨fun _ _ h => max_le_max le_rfl h, ?_, ?_⟩
  · exact (convexOn_const (0 : ℝ) (convex_univ : Convex ℝ (univ : Set ℝ))).sup
      (convexOn_id convex_univ)
  · intro h
    have hl : HasDerivWithinAt F 0 (Iic 0) 0 :=
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt).congr
        (fun _ ht => max_eq_left ht) (max_self _)
    have hr : HasDerivWithinAt F 1 (Ici 0) 0 :=
      (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt.congr
        (fun _ ht => max_eq_right ht) (max_self _)
    have h0 := hl.derivWithin (uniqueDiffWithinAt_Iic 0)
    have h1 := hr.derivWithin (uniqueDiffWithinAt_Ici 0)
    rw [h.derivWithin (uniqueDiffWithinAt_Iic 0)] at h0
    rw [h.derivWithin (uniqueDiffWithinAt_Ici 0)] at h1
    exact zero_ne_one (h0.symm.trans h1)

end NotesR057.D16.U1025

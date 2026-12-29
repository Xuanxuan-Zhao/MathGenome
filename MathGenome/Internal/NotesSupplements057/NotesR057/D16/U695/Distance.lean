import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D16.U695.Distance
import MathGenome.Internal.NotesSupplements057.NotesR057.D16.U695.Triangle
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Group.Integral

open MeasureTheory
open scoped ENNReal
namespace NotesR057.D16.U695

theorem distance_result : DistanceSpec := by
  intro K _ p hp ht
  let : Fact (1 ≤ p) := ⟨hp⟩
  have hn : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hr := ENNReal.toReal_pos hn ht
  have h := triangle_memLp K p
  refine ⟨h, ?_⟩
  intro j m hjm
  let F := fun (i : ℕ) (x : ℝ) => ‖triangle K i x‖ ^ p.toReal
  have hi (i : ℕ) : Integrable (F i) volume := (h i).integrable_norm_rpow hn ht
  have hpos : 0 < ∫ x, F 0 x := by
    apply (integral_pos_iff_support_of_nonneg
      (show 0 ≤ F 0 from fun x => Real.rpow_nonneg (norm_nonneg _) _) (hi 0)).2
    refine lt_of_lt_of_le (show 0 < volume (Set.Ioo (0 : ℝ) 2) by
      rw [Real.volume_Ioo]; norm_num) (measure_mono ?_)
    intro x hx
    have ha : |x - 1| < 1 := abs_lt.mpr (by constructor <;> linarith [hx.1, hx.2])
    have hb : triangle K 0 x ≠ 0 := by
      unfold triangle
      apply RCLike.ofReal_ne_zero.mpr
      simpa only [Nat.cast_zero, mul_zero, sub_zero, max_eq_right (sub_pos.mpr ha).le] using (sub_pos.mpr ha).ne'
    exact (Real.rpow_pos_of_pos (norm_pos_iff.mpr hb) p.toReal).ne'
  have shift (i : ℕ) : (∫ x, F i x) = ∫ x, F 0 x := by
    simpa [F, triangle] using
      integral_sub_right_eq_self (μ := volume) (F 0) (3 * (i : ℝ))
  have split : (fun x => ‖(triangle K j - triangle K m) x‖ ^ p.toReal) =
      fun x => F j x + F m x := by
    funext x
    by_cases hx : triangle K j x = 0
    · simp [F, hx, Real.zero_rpow hr.ne']
    · have hy : triangle K m x = 0 := by
        by_contra hy
        exact Set.disjoint_left.mp (triangle_disjoint K hjm) hx hy
      simp [F, hy, Real.zero_rpow hr.ne']
  rw [dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp, Lp.norm_toLp,
    toReal_eLpNorm, toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal hn ht ((h j).sub (h m)).aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal hn ht (h 0).aestronglyMeasurable, split,
    integral_add (hi j) (hi m), shift j, shift m, ← two_mul,
    Real.mul_rpow (by norm_num) hpos.le, one_div]
  exact ⟨rfl, mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos hpos _)⟩

end NotesR057.D16.U695

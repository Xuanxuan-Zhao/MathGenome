import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KSquare
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.SegmentLaws
import Mathlib.Analysis.Convex.Slope

/-! Concavity along lines and affine lower bounds in the proof of C04.10. -/

open unitInterval

namespace Geo05.KLineConcavity

universe u

variable {X : Type u} [MetricSpace X]

private def lineSegment (c : GeodesicLine X) (x y : ℝ) :
    GeodesicSegment (c.val x) (c.val y) := by
  let p : Path (c.val x) (c.val y) :=
    ⟨⟨fun t : I => c.val ((1 - (t : ℝ)) * x + (t : ℝ) * y),
      c.property.continuous.comp
        ((continuous_const.sub continuous_subtype_val).mul continuous_const |>.add
          (continuous_subtype_val.mul continuous_const))⟩,
      by simp, by simp⟩
  refine ⟨p, fun s t => ?_⟩
  change dist (c.val ((1 - (s : ℝ)) * x + (s : ℝ) * y))
      (c.val ((1 - (t : ℝ)) * x + (t : ℝ) * y)) = dist s t * dist (c.val x) (c.val y)
  rw [c.property.dist_eq, c.property.dist_eq, Real.dist_eq, Real.dist_eq]
  change |(1 - (s : ℝ)) * x + (s : ℝ) * y - ((1 - (t : ℝ)) * x + (t : ℝ) * y)| =
    |(s : ℝ) - (t : ℝ)| * |x - y|
  rw [show (1 - (s : ℝ)) * x + (s : ℝ) * y - ((1 - (t : ℝ)) * x + (t : ℝ) * y) =
      ((s : ℝ) - (t : ℝ)) * (y - x) by ring, abs_mul, abs_sub_comm y x]

theorem concaveOn_sq_dist_sub_sq (h : ReverseSquaredDistanceComparison X)
    (c : GeodesicLine X) (z : X) :
    ConcaveOn ℝ Set.univ (fun t : ℝ => dist z (c.val t) ^ 2 - t ^ 2) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul]
  have hweight : a = 1 - b := by linarith
  let t : I := ⟨b, hb, by linarith⟩
  have hcomp := h z (lineSegment c x y) t
  change (1 - b) * dist z (c.val x) ^ 2 + b * dist z (c.val y) ^ 2 -
      b * (1 - b) * dist (c.val x) (c.val y) ^ 2 ≤
        dist z (c.val ((1 - b) * x + b * y)) ^ 2 at hcomp
  rw [c.property.dist_eq, ← hweight] at hcomp
  have hsquare : (a * x + b * y) ^ 2 =
      a * x ^ 2 + b * y ^ 2 - b * a * dist x y ^ 2 := by
    rw [Real.dist_eq, sq_abs, hweight]
    ring
  rw [hsquare]
  linarith only [hcomp]

theorem exists_const_of_concaveOn_affine_lower_bound (f : ℝ → ℝ) (m b : ℝ)
    (hf : ConcaveOn ℝ Set.univ f) (hlower : ∀ t : ℝ, m * t + b ≤ f t) :
    ∃ k : ℝ, ∀ t : ℝ, f t = m * t + b + k := by
  let g : ℝ → ℝ := fun t => f t - (m * t + b)
  have hnonneg (t : ℝ) : 0 ≤ g t := sub_nonneg.mpr (hlower t)
  have hg : ConcaveOn ℝ Set.univ g := by
    refine ⟨convex_univ, ?_⟩
    intro x hx y hy a c ha hc hac
    have h := hf.2 hx hy ha hc hac
    simp only [smul_eq_mul] at h ⊢
    dsimp only [g]
    linarith only [h, congrArg (fun v : ℝ => v * b) hac]
  have equal_of_lt (x y : ℝ) (hxy : x < y) : g x = g y := by
    let slope := (g y - g x) / (y - x)
    have hpos : 0 < y - x := sub_pos.mpr hxy
    rcases lt_trichotomy 0 slope with hs | hs | hs
    · let u := x - (g x + 1) / slope
      have hux : u < x := sub_lt_self _ (div_pos (by linarith [hnonneg x]) hs)
      have hsec := hg.slope_anti_adjacent (Set.mem_univ u) (Set.mem_univ y) hux hxy
      have hmul : slope * (x - u) ≤ g x - g u :=
        (le_div_iff₀ (sub_pos.mpr hux)).mp hsec
      have heq : slope * (x - u) = g x + 1 := by
        dsimp only [u]
        rw [sub_sub_cancel, mul_div_cancel₀ _ hs.ne']
      rw [heq] at hmul
      linarith only [hmul, hnonneg u]
    · have hdiff : g y - g x = 0 := by
        rcases div_eq_zero_iff.mp hs.symm with h | h
        · exact h
        · exact (hpos.ne' h).elim
      linarith only [hdiff]
    · let v := y + (g y + 1) / (-slope)
      have hsv : 0 < -slope := neg_pos.mpr hs
      have hyv : y < v := lt_add_of_pos_right _ (div_pos (by linarith [hnonneg y]) hsv)
      have hsec := hg.slope_anti_adjacent (Set.mem_univ x) (Set.mem_univ v) hxy hyv
      have hmul : g v - g y ≤ slope * (v - y) :=
        (div_le_iff₀ (sub_pos.mpr hyv)).mp hsec
      have heq : slope * (v - y) = -(g y + 1) := by
        dsimp only [v]
        rw [add_sub_cancel_left, div_neg, mul_neg, mul_div_cancel₀ _ hs.ne]
      rw [heq] at hmul
      linarith only [hmul, hnonneg v]
  refine ⟨g 0, fun t => ?_⟩
  have h : g t = g 0 := by
    rcases lt_trichotomy t 0 with ht | ht | ht
    · exact equal_of_lt t 0 ht
    · rw [ht]
    · exact (equal_of_lt 0 t ht).symm
  exact sub_eq_iff_eq_add'.mp h

end Geo05.KLineConcavity

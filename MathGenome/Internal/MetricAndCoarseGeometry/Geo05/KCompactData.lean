import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.CompactApprox
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KFiniteData
import Mathlib.Analysis.SpecificLimits.Basic

open Filter GromovHausdorff
open scoped ENNReal Topology

namespace Geo05

universe u v

/-- Under compact Gromov–Hausdorff convergence, every finite tuple in the limit
has approximating tuples with convergent pairwise distances. -/
theorem finiteDistanceApproximation_of_compactGH
    (XSeq : ℕ → Type u) [∀ i, MetricSpace (XSeq i)]
    [∀ i, CompactSpace (XSeq i)] [∀ i, Nonempty (XSeq i)]
    (X : Type v) [MetricSpace X] [CompactSpace X] [Nonempty X]
    (h : CompactGHConverges XSeq X) : FiniteDistanceApproximation XSeq X := by
  classical
  let δ (i : ℕ) : ℝ := ghDist (XSeq i) X + 1 / ((i : ℝ) + 1)
  have hlt (i : ℕ) : ghDist (XSeq i) X < δ i :=
    lt_add_of_pos_right _ (one_div_pos.mpr (by positivity))
  have hδ (i : ℕ) : 0 ≤ 2 * δ i :=
    mul_nonneg zero_le_two (lt_of_le_of_lt dist_nonneg (hlt i)).le
  have hδlim : Tendsto δ atTop (𝓝 0) := by
    change Tendsto (fun i => ghDist (XSeq i) X) atTop (𝓝 0) at h
    simpa only [δ, add_zero] using h.add tendsto_one_div_add_atTop_nhds_zero_nat
  choose f hf hcover using fun i => exists_approximation_of_ghDist_lt (hlt i)
  have hdist (i : ℕ) (a b : XSeq i) :
      |dist (f i a) (f i b) - dist a b| ≤ 2 * δ i := by
    have hbound := (hf i).le
    rw [← Real.coe_toNNReal _ (hδ i), ENNReal.ofReal_coe_nnreal] at hbound
    simpa only [Real.coe_toNNReal _ (hδ i)] using (distortion_le_iff.mp hbound a b)
  intro n x
  choose y hy using fun i j =>
    isDenseWithin_range_iff.mp (hcover i) (x j) (Set.mem_univ _)
  have hy' (i : ℕ) (j : Fin n) : dist (f i (y i j)) (x j) ≤ 2 * δ i := by
    simpa only [Real.coe_toNNReal _ (hδ i)] using hy i j
  refine ⟨y, fun j k => tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  have hlim : Tendsto (fun i => 6 * δ i) atTop (𝓝 0) := by
    simpa only [mul_zero] using hδlim.const_mul 6
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) hlim
  calc
    dist (dist (y i j) (y i k)) (dist (x j) (x k)) ≤
        dist (dist (y i j) (y i k)) (dist (f i (y i j)) (f i (y i k))) +
          dist (dist (f i (y i j)) (f i (y i k))) (dist (x j) (x k)) :=
      dist_triangle _ _ _
    _ ≤ 2 * δ i + (dist (f i (y i j)) (x j) + dist (f i (y i k)) (x k)) := by
      apply add_le_add
      · rw [dist_comm, Real.dist_eq]
        exact hdist i (y i j) (y i k)
      · exact dist_dist_dist_le _ _ _ _
    _ ≤ 6 * δ i := by linarith [hy' i j, hy' i k]

end Geo05

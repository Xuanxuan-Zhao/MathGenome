import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.KnotData
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Field

noncomputable section
namespace JointExpansions.AN13

abbrev SplineData := KnotData
def splineCount := KnotData.n
def clampedKnots := KnotData.knots
def splineSpace := KnotData.space
def bsplineIndex := validIndex
def bSpline := bspline

open Filter Topology

theorem bspline_left_limit {t : List ℝ} {b : ℝ} (hb : t.getLast? = some b)
    (r i : ℕ) : Tendsto (bspline t r i) (𝓝[<] b) (𝓝 (bspline t r i b)) := by
  have hx : Tendsto (fun x : ℝ => x) (𝓝[<] b) (𝓝 b) := nhdsWithin_le_nhds
  induction r generalizing i with
  | zero =>
    have aux (u : ℝ) : ∀ᶠ x in 𝓝[<] b, u ≤ x ↔ u < b := by
      rcases lt_or_ge u b with h | h
      · filter_upwards [hx.eventually (lt_mem_nhds h)] with x hux
        exact iff_of_true (le_of_lt hux) h
      · filter_upwards [self_mem_nhdsWithin] with x hxb
        exact iff_of_false (not_le.mpr (lt_of_lt_of_le hxb h)) (not_lt.mpr h)
    apply tendsto_const_nhds.congr'
    filter_upwards [aux (knot t i), aux (knot t (i+1)), self_mem_nhdsWithin] with x hu hv hxb
    have hne : b ≠ x := ne_of_gt hxb
    have hv' : x < knot t (i+1) ↔ b ≤ knot t (i+1) := by
      rw [← not_le, hv, not_lt]
    simp only [bspline, hb, Option.some.injEq, hne, ite_false, ite_true, hu, hv']
  | succ r ih =>
    simp only [bspline]
    exact (((hx.sub tendsto_const_nhds).div_const _).mul (ih i)).add
      (((tendsto_const_nhds.sub hx).div_const _).mul (ih (i+1)))

namespace KnotData
variable (d : KnotData)

theorem knots_length : d.knots.length = d.n + (d.p + 1) := by
  simp only [knots, List.length_append, List.length_replicate, List.length_flatMap,
    ← List.sum_toFinset d.mult (List.nodup_finRange d.k), List.toFinset_finRange, n]

theorem knots_last : d.knots.getLast? = some d.b := by
  simp only [knots, List.replicate_succ', ← List.append_assoc, List.getLast?_concat]

theorem knots_ordered : d.knots.Pairwise (· ≤ ·) := by
  unfold knots
  rw [List.pairwise_append, List.pairwise_append, List.pairwise_flatMap]
  refine ⟨⟨List.pairwise_replicate.mpr (.inr le_rfl),
    ⟨fun _ _ => List.pairwise_replicate.mpr (.inr le_rfl), ?_⟩, ?_⟩,
    List.pairwise_replicate.mpr (.inr le_rfl), ?_⟩
  · refine (List.pairwise_lt_finRange d.k).imp ?_
    intro i j hij x hx y hy
    rw [(List.mem_replicate.mp hx).2, (List.mem_replicate.mp hy).2]
    exact (d.ordered hij).le
  · intro x hx y hy
    obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hy
    rw [(List.mem_replicate.mp hx).2, (List.mem_replicate.mp hj).2]
    exact (d.interior j).1.le
  · intro x hx y hy
    rw [(List.mem_replicate.mp hy).2]
    rcases List.mem_append.mp hx with ha | hi
    · rw [(List.mem_replicate.mp ha).2]
      exact d.ab.le
    · obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hi
      rw [(List.mem_replicate.mp hj).2]
      exact (d.interior j).2.le

end KnotData
end JointExpansions.AN13

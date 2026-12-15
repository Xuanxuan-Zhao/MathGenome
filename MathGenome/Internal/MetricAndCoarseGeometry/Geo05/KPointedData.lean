import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KFiniteData
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.PointedDiagonal
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

open Filter
open scoped NNReal Topology

namespace Geo05

universe u v

/-- Pointed approximation convergence gives simultaneous approximations of the
pairwise distances in each finite tuple of limit points. -/
theorem PointedApproxConverges.finiteDistanceApproximation
    {XSeq : ℕ → Type u} {X : Type v} [∀ i, MetricSpace (XSeq i)] [MetricSpace X]
    {o : ∀ i, XSeq i} {p : X} (h : PointedApproxConverges XSeq X o p) :
    FiniteDistanceApproximation XSeq X := by
  classical
  intro n x
  obtain ⟨R, ε, hR, _, hε, hmaps⟩ :=
    pointedApproxConverges_iff_exists_expanding_approximations.mp h
  have hinner : ∀ᶠ i in atTop, ∀ j, x j ∈ Metric.closedBall p (R i - (ε i : ℝ)) := by
    apply eventually_all.mpr
    intro j
    filter_upwards [hR.eventually_ge_atTop (dist (x j) p + 1),
      hε.eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with i hiR hiε
    have hiε' : (ε i : ℝ) ≤ 1 := le_of_lt hiε
    exact Metric.mem_closedBall.mpr <|
      le_sub_iff_add_le.mpr ((add_le_add_right hiε' _).trans hiR)
  let error (i : ℕ) : ℝ := (ε i : ℝ) + ((ε i : ℝ) + (ε i : ℝ))
  let good (i : ℕ) (y : Fin n → XSeq i) : Prop :=
    ∀ j k, dist (dist (y j) (y k)) (dist (x j) (x k)) ≤ error i
  have hgood : ∀ᶠ i in atTop, ∃ y, good i y := by
    filter_upwards [hmaps, hinner] with i hi hiInner
    obtain ⟨f, hf⟩ := hi
    choose z hz using fun j => isDenseWithin_range_iff.mp hf.denseWithin (x j) (hiInner j)
    refine ⟨fun j => (z j).val, fun j k => ?_⟩
    have hdist : dist (dist (z j) (z k)) (dist (f (z j)) (f (z k))) ≤ (ε i : ℝ) := by
      rw [Real.dist_eq, abs_sub_comm]
      exact distortion_le_iff.mp hf.distortion_le (z j) (z k)
    exact (dist_triangle _ (dist (f (z j)) (f (z k))) _).trans <|
      add_le_add hdist ((dist_dist_dist_le _ _ _ _).trans (add_le_add (hz j) (hz k)))
  -- Use the basepoint tuple wherever the estimate is unavailable.
  let y (i : ℕ) : Fin n → XSeq i :=
    if hi : ∃ yi, good i yi then Classical.choose hi else fun _ => o i
  refine ⟨y, fun j k => tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  have herror : Tendsto error atTop (𝓝 0) := by
    simpa only [error, add_zero] using hε.add (hε.add hε)
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ herror
  filter_upwards [hgood] with i hi
  have hy : good i (y i) := by
    simpa only [y, dite_eq_left hi] using Classical.choose_spec hi
  exact hy j k

end Geo05

import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KPrediction
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KBadScales
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false

open Filter
open scoped Topology

namespace Geo05

universe u

open BadScalesSpec (HasFailureAt)

/-- A local exclusion radius and the two-thirds contraction of failure
scales imply comparison for every hinge in a complete space. -/
theorem allHingesSatisfyComparison {X : Type u} [MetricSpace X] [CompleteSpace X]
    (localComparison : ∀ p : X, ∃ ε : ℝ, 0 < ε ∧
      ∀ q ∈ Metric.ball p ε, ¬ HasFailureAt q ε)
    (contractFailure : ∀ (p : X) (ℓ : ℝ), 0 < ℓ → HasFailureAt p ℓ →
      ∃ q ∈ Metric.ball p ℓ, HasFailureAt q (2 * ℓ / 3))
    (x a b : X) (h : Hinge x a b) : h.SatisfiesComparison := by
  classical
  by_contra hComparison
  have hFailure := h.failsComparison_iff_not.mpr hComparison
  let initialScale : ℝ := h.totalLength + 1
  have initialScale_pos : 0 < initialScale := by
    change 0 < (dist x a + dist x b) + 1
    positivity
  let scale (n : ℕ) : ℝ := initialScale * (2 / 3 : ℝ) ^ n
  have scale_pos (n : ℕ) : 0 < scale n := by
    dsimp [scale]
    positivity
  have scale_succ (n : ℕ) : scale (n + 1) = 2 * scale n / 3 := by
    simp only [scale, pow_succ]
    ring
  let start : {p : X // HasFailureAt p (scale 0)} :=
    ⟨a, x, a, b, h, Or.inl rfl, by simp [scale, initialScale], hFailure⟩
  have step (n : ℕ) (p : {p : X // HasFailureAt p (scale n)}) :
      ∃ q ∈ Metric.ball p.val (scale n), HasFailureAt q (scale (n + 1)) := by
    rw [scale_succ]
    exact contractFailure p.val (scale n) (scale_pos n) p.property
  let endpoints : (n : ℕ) → {p : X // HasFailureAt p (scale n)} :=
    Nat.rec start (fun n p => ⟨(step n p).choose, (step n p).choose_spec.2⟩)
  let points (n : ℕ) : X := (endpoints n).val
  have stepBound (n : ℕ) : dist (points n) (points (n + 1)) ≤ scale n := by
    have hNear : (step n (endpoints n)).choose ∈ Metric.ball (points n) (scale n) :=
      (step n (endpoints n)).choose_spec.1
    rw [dist_comm]
    exact (Metric.mem_ball.mp hNear).le
  have points_cauchy : CauchySeq points :=
    cauchySeq_of_le_geometric (2 / 3 : ℝ) initialScale (by norm_num) stepBound
  obtain ⟨limitPoint, points_tendsto⟩ := cauchySeq_tendsto_of_complete points_cauchy
  obtain ⟨ε, ε_pos, hExclude⟩ := localComparison limitPoint
  have scale_tendsto : Tendsto scale atTop (𝓝 (0 : ℝ)) := by
    simpa only [scale, mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one
        (show 0 ≤ (2 / 3 : ℝ) by norm_num) (by norm_num)).const_mul initialScale
  obtain ⟨N, hNear⟩ := Metric.tendsto_atTop.mp points_tendsto ε ε_pos
  obtain ⟨M, hSmall⟩ := Metric.tendsto_atTop.mp scale_tendsto ε ε_pos
  let n := max N M
  have hn : points n ∈ Metric.ball limitPoint ε := hNear n (le_max_left N M)
  have hnscale : scale n < ε := by
    have hDist := hSmall n (le_max_right N M)
    rw [Real.dist_eq, sub_zero, abs_of_pos (scale_pos n)] at hDist
    exact hDist
  obtain ⟨center, p, q, hinge, hEndpoint, hLength, hFail⟩ := (endpoints n).property
  exact hExclude (points n) hn ⟨center, p, q, hinge, hEndpoint, hLength.trans hnscale, hFail⟩

end Geo05

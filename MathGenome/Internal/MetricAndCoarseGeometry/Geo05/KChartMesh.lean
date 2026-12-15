import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KChartGrid
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KLocalJoins
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KSmallBalls
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KChartMesh
import Batteries.Tactic.OpenPrivate

/-! Existence of the subdivisions for the endpoint charts of C04.05. -/

open Set unitInterval
open scoped NNReal ENNReal

namespace Geo05.KChartMesh

open private uniform_local_distance dist_convexComb dist_parameter dist_parameter_le_one
  from MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KLocalJoins

universe u

variable {X : Type u} [MetricSpace X]

/-- The normalized time of a grid vertex. -/
noncomputable abbrev meshTime {n : ℕ} (i : Fin (n + 1)) : I :=
  ChartMeshSpec.meshTime i

private theorem uniformBall (h : HasConvexCATZeroBalls X) (c : C(I, X)) :
    ∃ δ > 0, ∀ t : I, ∃ (x : X) (r : ℝ), 0 < r ∧
      Metric.ball (c t) (6 * δ) ⊆ Metric.ball x r ∧
      GeodesicConvex (Metric.ball x r) ∧ CAT 0 (Metric.ball x r) := by
  choose R hR hball using h
  let r : X → ℝ := fun x => R x / 2
  have hr (x : X) : 0 < r x := half_pos (hR x)
  have hcat (x : X) := hball x (r x) (hr x) (half_lt_self (hR x))
  obtain ⟨ε, hε, hcover⟩ := lebesgue_number_lemma_of_metric
    (c := fun x : X => Metric.ball x (r x)) (isCompact_range c.continuous)
    (fun _ => Metric.isOpen_ball) (fun x _ => mem_iUnion.mpr ⟨x, Metric.mem_ball_self (hr x)⟩)
  refine ⟨ε / 6, by positivity, fun t => ?_⟩
  obtain ⟨x, hx⟩ := hcover (c t) (mem_range_self t)
  refine ⟨x, r x, hr x, ?_, (hcat x).2, (hcat x).1⟩
  simpa only [show 6 * (ε / 6) = ε by ring] using hx

private theorem edgeTimeDist {n : ℕ} (i : Fin n) :
    dist (meshTime i.castSucc) (meshTime i.succ) = 1 / (n : ℝ) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  rw [dist_parameter]
  change |(i.val : ℝ) / n - (↑(i.val + 1) : ℝ) / n| = _
  rw [← sub_div, Nat.cast_add, Nat.cast_one, show (i.val : ℝ) - (i.val + 1) = -1 by ring,
    abs_div, abs_neg, abs_one, abs_of_pos hn]

private theorem pairTimeDist {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) :
    dist (meshTime i.castSucc) (meshTime (ChartGridSpec.right i hi)) = 2 / (n : ℝ) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  rw [dist_parameter]
  change |(i.val : ℝ) / n - (↑(i.val + 2) : ℝ) / n| = _
  rw [← sub_div, Nat.cast_add, Nat.cast_ofNat,
    show (i.val : ℝ) - (i.val + 2) = -2 by ring, abs_div, abs_neg,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_pos hn]

private theorem midpointTime {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) :
    Icc.convexComb (meshTime i.castSucc) (meshTime (ChartGridSpec.right i hi))
      ChartGridSpec.halfway = meshTime i.succ := by
  apply Subtype.ext
  rw [Icc.coe_convexComb]
  change (1 - 1 / 2) * ((i.val : ℝ) / n) + 1 / 2 * ((↑(i.val + 2) : ℝ) / n) =
    (↑(i.val + 1) : ℝ) / n
  push_cast
  ring

/-- A based constant-speed local geodesic admits a chart grid with a uniform
CAT(0) ball margin and all successive subarcs shorter than the chart radius. -/
theorem meshExists : ChartMeshSpec.meshExists.{u} := by
  intro X _ hX hloc o c
  obtain ⟨δ, hδ, hball⟩ := uniformBall (hasConvexCATZeroBalls_of_locallyCATZero hX hloc) c.val
  obtain ⟨v, hv⟩ := c.property.2
  obtain ⟨η, hη, hdist⟩ := uniform_local_distance hv
  obtain ⟨n, hn⟩ := exists_nat_gt (max (2 : ℝ) (max (v / δ) (2 / η)))
  have hn₂ : 2 < n := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hn)
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlength : v / n < δ :=
    (div_lt_iff₀ hn₀).2 (by
      have h := (div_lt_iff₀ hδ).1 ((le_max_left (v / δ) (2 / η)).trans_lt
        ((le_max_right (2 : ℝ) _).trans_lt hn))
      rwa [mul_comm] at h)
  have hpair : 2 / (n : ℝ) < η :=
    (div_lt_iff₀ hn₀).2 (by
      have h := (div_lt_iff₀ hη).1 ((le_max_right (v / δ) (2 / η)).trans_lt
        ((le_max_right (2 : ℝ) _).trans_lt hn))
      rwa [mul_comm] at h)
  let p : Path o (c.val 1) := ⟨c.val, c.property.1, rfl⟩
  let hlip := KLocalJoins.lipschitz (v := ⟨v, hv.1⟩) hv
  let G : ChartGridSpec.Grid o δ n :=
    { vertices := fun i => c.val (meshTime i)
      radius_pos := hδ
      order_ge_two := hn₂.le
      start := by
        have hzero : meshTime (0 : Fin (n + 1)) = 0 := by
          apply Subtype.ext
          simp [meshTime, ChartMeshSpec.meshTime]
        rw [hzero]
        exact c.property.1
      edge_lt := fun i => by
        refine (hlip.dist_le_mul _ _).trans_lt ?_
        rw [edgeTimeDist]
        change v * (1 / (n : ℝ)) < δ
        simpa only [← mul_div_assoc, mul_one] using hlength
      midpoint := fun i hi => by
        let s := meshTime i.castSucc
        let t := meshTime (ChartGridSpec.right i hi)
        have hst : dist s t < η := (pairTimeDist i hi).trans_lt hpair
        refine ⟨⟨p.subpath s t, fun a b => ?_⟩, ?_⟩
        · change dist (c.val (Icc.convexComb s t a)) (c.val (Icc.convexComb s t b)) =
            |(a : ℝ) - (b : ℝ)| * dist (c.val s) (c.val t)
          rw [hdist s t hst, hdist _ _ (by
            rw [dist_convexComb]
            exact (mul_le_of_le_one_right dist_nonneg (dist_parameter_le_one a b)).trans_lt hst),
            dist_convexComb, ← dist_parameter]
          ring
        · change c.val (Icc.convexComb s t ChartGridSpec.halfway) = c.val (meshTime i.succ)
          rw [midpointTime]
      region := fun i => by
        obtain ⟨x, r, _, hsub, hconv, hcat⟩ := hball (meshTime i)
        exact ⟨Metric.ball x r, hsub, hconv, hcat⟩ }
  refine ⟨δ, n, G, hball, fun _ => rfl, fun i => ?_⟩
  change pathLength (p.subpath (meshTime i.castSucc) (meshTime i.succ)) < ENNReal.ofReal δ
  rw [KLocalJoins.subpathLength p hv, ← dist_parameter, edgeTimeDist, ← mul_div_assoc, mul_one]
  exact (ENNReal.ofReal_lt_ofReal_iff hδ).2 hlength

end Geo05.KChartMesh

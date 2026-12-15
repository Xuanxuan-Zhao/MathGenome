import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KAngles
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KComparison
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KFiniteData
import Mathlib.Data.Fin.VecNotation
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false

open Filter
open scoped Topology

namespace Geo05

open KModels

universe u v

private theorem tendsto_comparisonAngle_of_dist
    {k : ℝ} {XSeq : ℕ → Type u} [∀ i, MetricSpace (XSeq i)]
    {p x y : ∀ i, XSeq i} {a b c : ℝ}
    (ha : Tendsto (fun i => dist (p i) (x i)) atTop (𝓝 a))
    (hb : Tendsto (fun i => dist (p i) (y i)) atTop (𝓝 b))
    (hc : Tendsto (fun i => dist (x i) (y i)) atTop (𝓝 c))
    (h : AngleDefined k a b c) :
    (∀ᶠ i in atTop, AngleDefined k (dist (p i) (x i)) (dist (p i) (y i))
      (dist (x i) (y i))) ∧
    Tendsto (fun i => comparisonAngle k (dist (p i) (x i)) (dist (p i) (y i))
      (dist (x i) (y i))) atTop (𝓝 (comparisonAngle k a b c)) := by
  obtain ⟨_, _, _, _, _, _, perimeter⟩ := (admissibleLengths_iff k a b c).1 h.1
  have nearPerimeter :=
    (ENNReal.tendsto_ofReal ((ha.add hb).add hc)).eventually_lt_const perimeter
  have nearA := ha.eventually_const_lt h.2.1
  have nearB := hb.eventually_const_lt h.2.2
  have nearDomain :
      ∀ᶠ i in atTop, AngleDefined k (dist (p i) (x i)) (dist (p i) (y i))
        (dist (x i) (y i)) := by
    filter_upwards [nearA, nearB, nearPerimeter] with i hiA hiB hiPerimeter
    refine ⟨(admissibleLengths_iff k _ _ _).2 ?_, hiA, hiB⟩
    exact ⟨dist_nonneg, dist_nonneg, dist_nonneg, dist_triangle_right (p i) (x i) (y i),
      dist_triangle (p i) (x i) (y i), dist_triangle_left (x i) (y i) (p i),
      hiPerimeter⟩
  refine ⟨nearDomain, ?_⟩
  let lengths (i : ℕ) : ℝ × ℝ × ℝ := (dist (p i) (x i), dist (p i) (y i), dist (x i) (y i))
  let domain : Set (ℝ × ℝ × ℝ) := {r | AngleDefined k r.1 r.2.1 r.2.2}
  have limitWithin : Tendsto lengths atTop (𝓝[domain] (a, b, c)) :=
    tendsto_nhdsWithin_iff.2 ⟨ha.prodMk_nhds (hb.prodMk_nhds hc), nearDomain⟩
  have angleLimit := (KAngles.continuousOnComparisonAngle k (x := (a, b, c)) h).tendsto.comp
    limitWithin
  simpa only [Function.comp_def, lengths, Prod.fst, Prod.snd] using angleLimit

/-- A common lower curvature bound passes to a limit of finite distance data. -/
theorem cbb_of_finiteDistanceApproximation (k : ℝ) (XSeq : ℕ → Type u) (X : Type v)
    [∀ i, MetricSpace (XSeq i)] [MetricSpace X]
    (approx : FiniteDistanceApproximation XSeq X)
    (bounds : ∀ i, CBB k (XSeq i)) : CBB k X := by
  intro p x y z _ _ _ _ hxy hyz hzx
  obtain ⟨q, hq⟩ := approx 4 ![p, x, y, z]
  obtain ⟨nearXY, limXY⟩ :=
    tendsto_comparisonAngle_of_dist (hq 0 1) (hq 0 2) (hq 1 2) hxy
  obtain ⟨nearYZ, limYZ⟩ :=
    tendsto_comparisonAngle_of_dist (hq 0 2) (hq 0 3) (hq 2 3) hyz
  obtain ⟨nearZX, limZX⟩ :=
    tendsto_comparisonAngle_of_dist (hq 0 3) (hq 0 1) (hq 3 1) hzx
  refine le_of_tendsto ((limXY.add limYZ).add limZX) ?_
  filter_upwards [nearXY, nearYZ, nearZX] with i hiXY hiYZ hiZX
  exact bounds i (q i 0) (q i 1) (q i 2) (q i 3)
    (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _)
    hiXY hiYZ hiZX

end Geo05

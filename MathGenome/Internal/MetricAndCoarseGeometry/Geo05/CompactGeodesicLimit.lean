import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.CompactApprox
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.PointedLimits
import Mathlib.Analysis.SpecificLimits.Basic
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.CompactGeodesicLimit

open Filter GromovHausdorff
open scoped NNReal ENNReal Topology

namespace Geo05

universe u v

/-- Recenter a whole-space map at a source point whose image is near the target basepoint. -/
private theorem exists_pointedApproximation_of_approximation
    {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    {o : X} {p : Y} {f : X → Y} {δ ε : ℝ≥0} {R : ℝ}
    (hf : IsApproximation δ f) (ho : dist (f o) p ≤ (δ : ℝ))
    (hR : 0 < R) (hε : 0 < ε) (hεR : (ε : ℝ) < R)
    (hδε : 3 * (δ : ℝ) ≤ (ε : ℝ)) :
    ∃ g : Metric.closedBall o R → Y, IsPointedApproximation o p R ε g := by
  classical
  let g : Metric.closedBall o R → Y := fun x => if (x : X) = o then p else f x
  have hmove (x : Metric.closedBall o R) : dist (g x) (f x) ≤ (δ : ℝ) := by
    by_cases hx : (x : X) = o
    · simpa [g, hx, dist_comm p (f o)] using ho
    · simp [g, hx]
  have hdis := distortion_le_iff.mp hf.1
  refine ⟨g, ⟨hR, hε, hεR, by simp [g], distortion_le_iff.mpr ?_,
    isDenseWithin_range_iff.mpr ?_⟩⟩
  · intro x x'
    have hdiff : |dist (g x) (g x') - dist (f x) (f x')| ≤ 2 * (δ : ℝ) := by
      rw [← Real.dist_eq]
      exact (dist_dist_dist_le _ _ _ _).trans (by linarith [hmove x, hmove x'])
    change |dist (g x) (g x') - dist (x : X) (x' : X)| ≤ (ε : ℝ)
    exact (abs_sub_le _ (dist (f x) (f x')) _).trans
      (by linarith [hdiff, hdis (x : X) (x' : X)])
  · intro y hy
    have hyr := Metric.mem_closedBall.mp hy
    obtain ⟨x, hx⟩ := isDenseWithin_range_iff.mp hf.2 y (Set.mem_univ y)
    have hrad : dist x o ≤ R := by
      linarith [(abs_le.mp (hdis x o)).1, dist_triangle4 (f x) y p (f o),
        (dist_comm p (f o)).trans_le ho]
    let xR : Metric.closedBall o R := ⟨x, Metric.mem_closedBall.mpr hrad⟩
    refine ⟨xR, ?_⟩
    have h := hmove xR
    change dist (g xR) (f x) ≤ (δ : ℝ) at h
    linarith [dist_triangle (g xR) (f x) y, δ.coe_nonneg]

section

variable {X : ℕ → Type u} {Y : Type v} [∀ i, MetricSpace (X i)] [MetricSpace Y]
  [∀ i, CompactSpace (X i)] [CompactSpace Y] [∀ i, Nonempty (X i)] [Nonempty Y]

/-- Any chosen limit basepoint admits compatible source basepoints for pointed convergence. -/
private theorem exists_pointedApproxConverges_of_compactGHConverges
    (hconv : CompactGHConverges X Y) (p : Y) :
    ∃ o : ∀ i, X i, PointedApproxConverges X Y o p := by
  let bound (i : ℕ) : ℝ := ghDist (X i) Y + 1 / ((i : ℝ) + 1)
  have hbound (i : ℕ) : ghDist (X i) Y < bound i :=
    lt_add_of_pos_right _ (by positivity)
  have hpos (i : ℕ) : 0 < bound i := dist_nonneg.trans_lt (hbound i)
  let δ (i : ℕ) : ℝ≥0 := Real.toNNReal (2 * bound i)
  have hδ (i : ℕ) : (δ i : ℝ) = 2 * bound i :=
    Real.coe_toNNReal _ (mul_nonneg zero_le_two (hpos i).le)
  have happ (i : ℕ) : ∃ f : X i → Y, IsApproximation (δ i) f := by
    obtain ⟨f, hdis, hdense⟩ := exists_approximation_of_ghDist_lt (hbound i)
    rw [← hδ i, ENNReal.ofReal_coe_nnreal] at hdis
    exact ⟨f, hdis.le, hdense⟩
  choose f hf using happ
  have hbase (i : ℕ) : ∃ o : X i, dist (f i o) p ≤ (δ i : ℝ) :=
    isDenseWithin_range_iff.mp (hf i).2 p (Set.mem_univ p)
  choose o ho using hbase
  refine ⟨o, ?_⟩
  intro R hR ε hε hεR
  have hlim : Tendsto (fun i => 3 * (δ i : ℝ)) atTop (𝓝 0) := by
    have hb : Tendsto bound atTop (𝓝 0) := by
      simpa only [zero_add] using
        (show Tendsto (fun i => ghDist (X i) Y) atTop (𝓝 0) from hconv).add
          tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [hδ, mul_zero] using (hb.const_mul 2).const_mul 3
  have hε' : 0 < (ε : ℝ) := hε
  filter_upwards [hlim.eventually (gt_mem_nhds hε')] with i hi
  exact exists_pointedApproximation_of_approximation (hf i) (ho i) hR hε hεR hi.le

/-- Compact Gromov–Hausdorff convergence preserves geodesicity. -/
theorem geodesicOfCompactGHConverges
    (hX : ∀ i, Geodesic (X i)) (hconv : CompactGHConverges X Y) : Geodesic Y := by
  obtain ⟨p⟩ := ‹Nonempty Y›
  obtain ⟨o, hp⟩ := exists_pointedApproxConverges_of_compactGHConverges hconv p
  exact geodesicOfProperPointedLimitOfProperGeodesicSpaces hX hp

end

end Geo05

import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Pointed
import Mathlib.Tactic.Linarith

open scoped NNReal
open Filter

namespace Geo05

universe u v

private theorem hasNet_of_pointedApproximation
    {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    {o : X} {p : Y} {R : ℝ} {δ ε : ℝ≥0}
    {f : Metric.closedBall o R → Y} (hf : IsPointedApproximation o p R δ f)
    {N : Set Y} (hN : IsDenseWithin δ (Metric.closedBall p (R + 1)) N)
    (hδ : (δ : ℝ) ≤ 1) (hmesh : 3 * (δ : ℝ) ≤ ε)
    {k : ℕ} (hcard : N.encard ≤ k) : HasNet ε (Metric.closedBall o R) k := by
  let occupied : Set Y := {y ∈ N | ∃ x : Metric.closedBall o R, dist (f x) y ≤ (δ : ℝ)}
  have hexists (y : occupied) :
      ∃ x : Metric.closedBall o R, dist (f x) y ≤ (δ : ℝ) := y.property.2
  choose representative hrep using hexists
  let center (y : occupied) : X := representative y
  refine ⟨Set.range center, ⟨?_, isDenseWithin_iff.mpr ?_⟩, ?_⟩
  · rintro _ ⟨y, rfl⟩
    exact (representative y).property
  · intro x hx
    let x' : Metric.closedBall o R := ⟨x, hx⟩
    have hx' : f x' ∈ Metric.closedBall p (R + 1) := Metric.mem_closedBall.mpr
      ((hf.dist_le x').trans (add_le_add_right hδ R))
    obtain ⟨y, hy, hxy⟩ := isDenseWithin_iff.mp hN _ hx'
    let y' : occupied := ⟨y, hy, x', hxy⟩
    refine ⟨center y', Set.mem_range_self y', ?_⟩
    have htarget := dist_triangle (f x') y (f (representative y'))
    have hnear : dist y (f (representative y')) ≤ (δ : ℝ) := by
      rw [dist_comm]
      exact hrep y'
    have hdist := (abs_le.mp (distortion_le_iff.mp hf.distortion_le x' (representative y'))).1
    change dist x' (representative y') ≤ (ε : ℝ)
    linarith
  · have hsubset : occupied ⊆ N := fun _ hy => hy.1
    have hrange : (Set.range center).encard ≤ occupied.encard := by
      rw [← Set.image_univ]
      exact (Set.encard_image_le center Set.univ).trans_eq (Set.encard_univ occupied)
    exact hrange.trans ((Set.encard_le_encard hsubset).trans hcard)

/-- Pointed convergence to a proper space gives uniform internal covering bounds
for the bounded balls of the sequence of proper spaces. -/
theorem uniformLocalCovering_of_pointedApproxConverges
    {X : ℕ → Type u} {Y : Type v} [∀ i, MetricSpace (X i)] [MetricSpace Y]
    [∀ i, ProperSpace (X i)] [ProperSpace Y] (o : ∀ i, X i) (p : Y)
    (h : PointedApproxConverges X Y o p) : UniformLocalCovering X o := by
  classical
  intro R hR ε hε
  have hε' : 0 < (ε : ℝ) := by exact_mod_cast hε
  obtain ⟨d, hd, hdlt⟩ := exists_between
    (show 0 < min R (min ((ε : ℝ) / 3) 1) by positivity)
  let δ : ℝ≥0 := ⟨d, hd.le⟩
  have hδ : 0 < δ := hd
  obtain ⟨hdR, hdε, hd1⟩ := lt_min_iff.mp hdlt |>.imp_right lt_min_iff.mp
  have hmesh : 3 * (δ : ℝ) ≤ ε := by
    change 3 * d ≤ (ε : ℝ)
    linarith
  obtain ⟨N, _, hNfinite, hN⟩ := Metric.exists_finite_isCover_of_isCompact hδ.ne'
    (isCompact_closedBall p (R + 1))
  obtain ⟨k, hcard⟩ := hNfinite.exists_encard_eq_coe
  obtain ⟨m, hm⟩ := eventually_atTop.mp (h R hR δ hδ hdR)
  have htail (i : ℕ) (hi : m ≤ i) : HasNet ε (Metric.closedBall (o i) R) k := by
    obtain ⟨f, hf⟩ := hm i hi
    exact hasNet_of_pointedApproximation hf hN hd1.le hmesh hcard.le
  have heach (i : ℕ) : ∃ k : ℕ, HasNet ε (Metric.closedBall (o i) R) k := by
    obtain ⟨M, hMsub, hMfinite, hM⟩ := Metric.exists_finite_isCover_of_isCompact hε.ne'
      (isCompact_closedBall (o i) R)
    obtain ⟨l, hl⟩ := hMfinite.exists_encard_eq_coe
    exact ⟨l, M, ⟨hMsub, hM⟩, hl.le⟩
  choose n hn using heach
  refine ⟨max k ((Finset.range m).sup n), fun i => ?_⟩
  by_cases hi : i < m
  · obtain ⟨M, hM, hMcard⟩ := hn i
    have hle : n i ≤ (Finset.range m).sup n := Finset.le_sup (Finset.mem_range.mpr hi)
    exact ⟨M, hM, hMcard.trans (WithTop.coe_le_coe.mpr (hle.trans (le_max_right _ _)))⟩
  · obtain ⟨M, hM, hMcard⟩ := htail i (le_of_not_gt hi)
    exact ⟨M, hM, hMcard.trans (WithTop.coe_le_coe.mpr (le_max_left _ _))⟩

end Geo05

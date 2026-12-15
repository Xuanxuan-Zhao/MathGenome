import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MBrunn
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MDiameter

open MeasureTheory Metric Set unitInterval
open scoped ENNReal

namespace Geo05

universe u

/-- The diameter bound of D03.04 for the weak finite-dimensional CD condition. -/
theorem diameter_le_of_CD {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] (K N : ℝ) (m : ProbabilityMeasure X) (hK : 0 < K) (hCD : CD K N m) :
    Metric.diam (Set.univ : Set X) ≤ Real.pi * Real.sqrt ((N - 1) / K) := by
  let D := Real.pi * Real.sqrt ((N - 1) / K)
  have hN : 1 < N := hCD.2.2.2.1
  have hD : 0 ≤ D := mul_nonneg Real.pi_pos.le (Real.sqrt_nonneg _)
  have hcutoff : MDistortion.D K N = ENNReal.ofReal D := by
    rw [MDistortion.D_eq K N hN, ite_eq_left hK]
  apply diam_le_of_forall_dist_le hD
  intro x _ y _
  by_contra! hxy
  let ε := (dist x y - D) / 3
  have hε : 0 < ε := by dsimp [ε]; linarith
  let A₀ := closedBall x ε
  let A₁ := closedBall y ε
  have hx : x ∈ A₀ := mem_closedBall_self hε.le
  have hy : y ∈ A₁ := mem_closedBall_self hε.le
  have hA₀ : IsCompact A₀ := isClosed_closedBall.isCompact
  have hA₁ : IsCompact A₁ := isClosed_closedBall.isCompact
  have : m.toMeasure.IsOpenPosMeasure := hCD.2.2.1
  let t : I := ⟨1 / 2, by constructor <;> norm_num⟩
  have ht₀ : 0 < (t : ℝ) := by change 0 < (1 : ℝ) / 2; norm_num
  have ht₁ : (t : ℝ) < 1 := by change (1 : ℝ) / 2 < 1; norm_num
  have hfinite := (brunnMinkowski_infima_lt_top K N m hCD hA₀ hA₁
    (measure_closedBall_pos m.toMeasure x hε) (measure_closedBall_pos m.toMeasure y hε)
    N le_rfl t ht₀ ht₁).2
  let R := (fun z : X × X => dist z.1 z.2) '' (A₀ ×ˢ A₁)
  let J := Icc (sInf R) (sSup R)
  change (⨅ r : J, MDistortion.tau K N (t : ℝ) r) < ⊤ at hfinite
  have hmin : IsLeast R (sInf R) :=
    (pairDistance_extrema hA₀ hA₁ ⟨x, hx⟩ ⟨y, hy⟩).1
  have hDmin : D < sInf R := by
    obtain ⟨⟨u, v⟩, huv, heq⟩ := hmin.1
    have hxu : dist x u ≤ ε := by
      rw [dist_comm x u]
      exact mem_closedBall.mp huv.1
    have hvy : dist v y ≤ ε := mem_closedBall.mp huv.2
    have htri := dist_triangle4 x u v y
    change dist u v = sInf R at heq
    dsimp [ε] at hxu hvy
    linarith
  have hinfinite : ⊤ ≤ ⨅ r : J, MDistortion.tau K N (t : ℝ) r := by
    apply le_iInf
    intro r
    have hr : D < (r : ℝ) := hDmin.trans_le r.property.1
    have hrpos : 0 < (r : ℝ) := hD.trans_lt hr
    rw [MDistortion.tau, ite_eq_right hrpos.ne', ite_eq_left
      (hcutoff.trans_le (ENNReal.ofReal_le_ofReal hr.le))]
  exact (not_lt_of_ge hinfinite) hfinite

end Geo05

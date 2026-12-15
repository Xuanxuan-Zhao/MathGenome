import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KLiftLocal
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KLiftComplete
import Mathlib.Topology.MetricSpace.Cauchy

open Filter
open scoped ENNReal Topology

namespace Geo05

open Specs.Geo05.KLiftLocal (sheet)

/-- Every metric realizing the lifted distance is complete when the base is complete. -/
theorem complete_of_liftedDistance
    {E Y : Type*} [TopologicalSpace E] [MetricSpace Y] [CompleteSpace Y]
    (p : E → Y) (hp : IsCoveringMap p) (hs : Function.Surjective p)
    (hY : LengthSpace Y) (hcat : LocallyCATZero Y) (m : MetricSpace E)
    (hm : ∀ a b, m.toEDist.edist a b = Specs.Geo05.KLiftDistance.liftedDistanceValue p a b) :
    @CompleteSpace E m.toPseudoMetricSpace.toUniformSpace := by
  let _ := m
  apply @Metric.complete_of_cauchySeq_tendsto E m.toPseudoMetricSpace
  intro u hu
  have hc := EMetric.cauchySeq_iff.mp hu
  have hpCauchy : CauchySeq (fun n => p (u n)) := by
    apply EMetric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := hc ε hε
    refine ⟨N, fun i hi j hj => ?_⟩
    calc
      edist (p (u i)) (p (u j)) ≤ liftedDistance p (u i) (u j) :=
        edist_le_liftedDistance p (u i) (u j)
      _ = edist (u i) (u j) := (hm (u i) (u j)).symm
      _ < ε := hN i hi j hj
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hpCauchy
  obtain ⟨hdisc, t, R, hR, hcharts⟩ := liftedBallCharts p hp hs hY hcat y
  let _ := hdisc
  let r := R / 2
  have hr : 0 < r := half_pos hR
  obtain ⟨hsub, hball, _⟩ := hcharts r hr (by dsimp [r]; linarith)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hy (r / 4) (by positivity)
  obtain ⟨N₂, hN₂⟩ := hc (ENNReal.ofReal (r / 4)) (ENNReal.ofReal_pos.mpr (by positivity))
  let N := max N₁ N₂
  have hnear : dist (p (u N)) y < r / 4 := hN₁ N (le_max_left _ _)
  let i := (t (u N)).2
  have hanchor : u N ∈ sheet t (Metric.ball y r) i :=
    ⟨Metric.mem_ball.mpr (hnear.trans (by linarith)), rfl⟩
  -- The distance to the complement prevents the Cauchy tail from changing sheets.
  have htail (n : ℕ) (hn : N ≤ n) : u n ∈ sheet t (Metric.ball y r) i := by
    by_contra hout
    have hmargin := liftedDistanceToSheetComplement t y r hsub i (u N) (u n) hanchor hout
    rw [← hm] at hmargin
    have hsmall := hN₂ N (le_max_right _ _) n ((le_max_right N₁ N₂).trans hn)
    have hquarter : r / 4 ≤ r - dist (p (u N)) y := by linarith
    exact hsmall.not_ge ((ENNReal.ofReal_le_ofReal hquarter).trans hmargin)
  have hybase := hsub (Metric.mem_ball_self hr)
  let a := t.toOpenPartialHomeomorph.symm (y, i)
  have hpa : p a = y := t.proj_symm_apply' hybase
  have ha : a ∈ sheet t (Metric.ball y r) i := by
    refine ⟨?_, ?_⟩
    · rw [hpa]
      exact Metric.mem_ball_self hr
    · change (t a).2 = (y, i).2
      exact congrArg Prod.snd (t.apply_symm_apply' (x := i) hybase)
  refine ⟨a, EMetric.tendsto_atTop.mpr ?_⟩
  intro ε hε
  obtain ⟨M, hM⟩ := EMetric.tendsto_atTop.mp hy ε hε
  refine ⟨max N M, fun n hn => ?_⟩
  change m.toEDist.edist (u n) a < ε
  rw [hm, liftedDistanceOnSheet hp.continuous t y r hsub hball i (u n) a
    (htail n ((le_max_left _ _).trans hn)) ha, hpa]
  exact hM n ((le_max_right _ _).trans hn)

/-- The projected-length metric on a covering over a complete locally CAT(0)
length space is complete. -/
theorem liftedMetricComplete : Specs.Geo05.KLiftComplete.LiftedMetricComplete := by
  intro E Y τ _ _ _ p hp hs hY hcat
  obtain ⟨_, m, htop, hm⟩ := liftedMetric p hp hs hY hcat
  exact ⟨m, htop, hm, complete_of_liftedDistance p hp hs hY hcat m hm⟩

end Geo05

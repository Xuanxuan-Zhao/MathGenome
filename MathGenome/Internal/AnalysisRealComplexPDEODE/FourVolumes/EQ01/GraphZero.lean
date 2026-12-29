import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.GraphZero
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.SpectralHeat

open ExpandedFA.Unbounded Filter Set
open scoped NNReal Topology Classical

namespace FourVolumes.EQ01.GraphZero
open PositiveOperators
universe u v

private structure Orbit {X : Type*} [MetricSpace X] (f : ℝ≥0 → X) : Prop where
  cont : Continuous f
  shift : ∀ t d, dist (f t) (f (t + d)) ≤ dist (f 0) (f d)

-- Shift the entire interval into a positive strip. The cost of shifting
-- each orbit is controlled by its displacement at the origin.
private theorem criterion {X : Type*} [MetricSpace X] (F : ℕ → ℝ≥0 → X) (f : ℝ≥0 → X)
    (hF : ∀ n, Orbit (F n)) (hf : Orbit f)
    (ha : ∀ d b, 0 < d → d < b → TendstoUniformlyOn F f atTop (Icc d b)) :
    (∀ b, 0 < b → TendstoUniformlyOn F f atTop (Ioc 0 b)) ↔
      Tendsto (fun n => F n 0) atTop (𝓝 (f 0)) := by
  constructor
  · intro hu
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hu 1 zero_lt_one)
      (ε / 2) (half_pos he)] with n hn
    rw [dist_comm]
    have h := (hf.cont.dist (hF n).cont).continuousWithinAt
      (s := Ioi 0) (x := 0)
    apply lt_of_le_of_lt _ (half_lt_self he)
    apply le_of_tendsto h
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ≥0) < 1)] with t ht
    exact (hn t ht).le
  · intro hp b hb
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε he => ?_
    have he6 : 0 < ε / 6 := by positivity
    have ht : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := hf.cont.continuousWithinAt
    obtain ⟨d, hd, hsmall⟩ := (eventually_mem_nhdsWithin.and
      (Metric.tendsto_nhds.mp ht _ he6)).exists
    have hpos : 0 < d := hd
    have hs := ha d (d + b) hpos (lt_add_of_pos_right _ hb)
    filter_upwards [Metric.tendsto_nhds.mp hp _ he6,
      Metric.tendstoUniformlyOn_iff.mp hs _ he6] with n hn hu
    intro t ht'
    have hd' := hu d ⟨le_rfl, le_self_add⟩
    have ht'' := hu (t + d) (by rw [add_comm t d]; exact ⟨le_self_add, add_le_add_right ht'.2 _⟩)
    have h1 := hf.shift t d
    have h2 := (hF n).shift t d
    have h3 := dist_triangle (F n 0) (f 0) (F n d)
    have h4 := dist_triangle (f 0) (f d) (F n d)
    rw [dist_comm (f d)] at hsmall
    rw [dist_comm (F n t)] at h2
    exact lt_of_le_of_lt (dist_triangle4 (f t) (f (t+d)) (F n (t+d)) (F n t))
      (by linarith)

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H]

private theorem heatOrbit (A : Operator 𝕜 H H) (x : H) :
    Orbit (fun t => heat A t x) := by
  unfold heat PositiveOperators.Expected.heatValue
  split
  next h =>
    refine ⟨SemigroupFacts.strong_continuity h.choose x, ?_⟩
    intro t d
    rw [h.choose.at_zero, h.choose.add_time, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, dist_eq_norm, dist_eq_norm, ← map_sub]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (h.choose_spec.2 t))
  next => exact ⟨continuous_const, fun _ _ => le_rfl⟩

private theorem projectedOrbit (K : ClosedSubmodule 𝕜 H) (A : Operator 𝕜 K K) (x : H) :
    Orbit (fun t => projectedHeat K A t x) := by
  have h := heatOrbit A (K.toSubmodule.orthogonalProjectionOnto x)
  exact ⟨continuous_subtype_val.comp h.cont, h.shift⟩

theorem projectionCriterion : Expected.projectionCriterion.{u,v} := by
  intro 𝕜 H _ _ _ _ K L A B _ _ r _ ha
  have hc := fun x : H => criterion (fun n t => projectedHeat (K n) (A n) t x)
    (fun t => projectedHeat L B t x) (fun n => projectedOrbit _ _ x)
    (projectedOrbit _ _ x) (fun d b hd hb => ha d b hd hb x)
  simp only [projectedHeat_zero] at hc
  constructor
  · exact fun hu x => (hc x).mp (fun b hb => hu b hb x)
  · exact fun hp b hb x => (hc x).mpr (hp x) b hb

end FourVolumes.EQ01.GraphZero

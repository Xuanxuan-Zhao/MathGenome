import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.UltraDiagonal
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Cauchy

open Filter
open scoped Topology

namespace Geo05

universe u

/-- The pointed metric ultralimit along a free ultrafilter is complete. -/
theorem ultralimitComplete (ω : Ultrafilter ℕ) (hω : FreeUltrafilter ω)
    (X : ℕ → Type u) [∀ i, MetricSpace (X i)] (o : ∀ i, X i) :
    CompleteSpace (Ultralimit ω X o) := by
  refine Metric.complete_of_cauchySeq_tendsto fun x hx => ?_
  obtain ⟨f, hf, hgap⟩ := Metric.exists_subseq_bounded_of_cauchySeq x hx
    (fun j => (1 / 2 : ℝ) ^ (j + 1)) (fun j => pow_pos (by norm_num) _)
  obtain ⟨y, hy⟩ := existsUltralimitDiagonal ω hω (x ∘ f) (fun j => by
    simpa only [Function.comp_apply, dist_comm (x (f j))] using
      (hgap j (f (j + 1)) (hf.monotone (Nat.le_succ j))).le)
  have htail : Tendsto (fun j : ℕ => 2 * (1 / 2 : ℝ) ^ j) atTop (𝓝 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one
      (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    simpa only [mul_zero] using hpow.const_mul 2
  have hsub : Tendsto (x ∘ f) atTop (𝓝 y) :=
    tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ => dist_nonneg)
      (fun j => (dist_comm ((x ∘ f) j) y).le.trans (hy j)) htail
  exact ⟨y, tendsto_nhds_of_cauchySeq_of_subseq hx hf.tendsto_atTop hsub⟩

end Geo05

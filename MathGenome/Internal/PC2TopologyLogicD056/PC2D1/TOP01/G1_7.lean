import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.G1_7
import Mathlib.Topology.MetricSpace.Pseudo.Basic

open Filter Set Topology

namespace PC2D1.TOP01

universe u

theorem compact_iff_subsequence (X : Type u) [MetricSpace X] :
    CompactSpace X ↔
    ∀ x : ℕ → X, ∃ a : X, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 a) := by
  rw [← isCompact_univ_iff, isCompact_iff_isSeqCompact]
  constructor
  · intro h x
    obtain ⟨a, _, hsub⟩ := h (x := x) (fun _ => mem_univ _)
    exact ⟨a, hsub⟩
  · intro h x _
    obtain ⟨a, hsub⟩ := h x
    exact ⟨a, mem_univ _, hsub⟩

theorem compact_iff_complete_totallyBounded (X : Type u) [MetricSpace X] :
    CompactSpace X ↔
    CompleteSpace X ∧ TotallyBounded (univ : Set X) := by
  rw [← isCompact_univ_iff, isCompact_iff_totallyBounded_isComplete,
    completeSpace_iff_isComplete_univ, and_comm]

theorem complete_iff_cauchy_converges (X : Type u) [MetricSpace X] :
    CompleteSpace X ↔
    ∀ x : ℕ → X, CauchySeq x → ∃ a : X, Tendsto x atTop (𝓝 a) := by
  constructor
  · intro h x hx
    exact cauchySeq_tendsto_of_complete hx
  · exact Metric.complete_of_cauchySeq_tendsto

theorem totallyBounded_iff_ball_cover (X : Type u) [MetricSpace X] :
    TotallyBounded (univ : Set X) ↔
    ∀ ε : ℝ, 0 < ε → ∃ t : Set X, t.Finite ∧ univ ⊆ ⋃ y ∈ t, Metric.ball y ε := by
  exact Metric.totallyBounded_iff

end PC2D1.TOP01

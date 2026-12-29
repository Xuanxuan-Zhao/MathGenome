import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.Cauchy

namespace FourVolumes.AN01

private theorem norm_cauchy_criterion {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (u : ℕ → E) :
    (∃ x : E, ∀ ε : ℝ, ε > 0 → ∃ N, ∀ n ≥ N, ‖u n - x‖ < ε) ↔
      ∀ ε : ℝ, ε > 0 → ∃ N, ∀ n ≥ N, ∀ m ≥ N, ‖u n - u m‖ < ε := by
  simp only [← dist_eq_norm, ← Metric.tendsto_atTop, ← Metric.cauchySeq_iff]
  exact ⟨fun ⟨_, h⟩ => h.cauchySeq, cauchySeq_tendsto_of_complete⟩

theorem real_cauchy_criterion (u : ℕ → ℝ) :
    (∃ x : ℝ, ∀ ε : ℝ, ε > 0 → ∃ N, ∀ n ≥ N, ‖u n - x‖ < ε) ↔
      ∀ ε : ℝ, ε > 0 → ∃ N, ∀ n ≥ N, ∀ m ≥ N, ‖u n - u m‖ < ε :=
  norm_cauchy_criterion u

theorem complex_cauchy_criterion (u : ℕ → ℂ) :
    (∃ x : ℂ, ∀ ε : ℝ, ε > 0 → ∃ N, ∀ n ≥ N, ‖u n - x‖ < ε) ↔
      ∀ ε : ℝ, ε > 0 → ∃ N, ∀ n ≥ N, ∀ m ≥ N, ‖u n - u m‖ < ε :=
  norm_cauchy_criterion u

end FourVolumes.AN01

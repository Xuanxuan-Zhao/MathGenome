import Mathlib.Analysis.Complex.Basic

namespace Specs.FourVolumes.AN01

def real_cauchy_criterion : Prop :=
  ∀ u : ℕ → ℝ, (∃ x : ℝ, ∀ ε : ℝ, ε > 0 → ∃ N, ∀ n ≥ N, ‖u n - x‖ < ε) ↔
    ∀ ε : ℝ, ε > 0 → ∃ N, ∀ n ≥ N, ∀ m ≥ N, ‖u n - u m‖ < ε

def complex_cauchy_criterion : Prop :=
  ∀ u : ℕ → ℂ, (∃ x : ℂ, ∀ ε : ℝ, ε > 0 → ∃ N, ∀ n ≥ N, ‖u n - x‖ < ε) ↔
    ∀ ε : ℝ, ε > 0 → ∃ N, ∀ n ≥ N, ∀ m ≥ N, ‖u n - u m‖ < ε

end Specs.FourVolumes.AN01

import Mathlib.Analysis.Calculus.ContDiff.Basic

open scoped ContDiff Topology
open Filter
namespace Specs.IndexGeometry.TOP08.Whitney

abbrev quadrant := {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 ≤ z.2}

def quadrant_extension : Prop :=
  ∀ n : ℕ, ∀ x ∈ quadrant, ∀ f : (ℝ × ℝ) → (Fin n → ℝ),
    (∀ᶠ y in 𝓝[quadrant] x, ContDiffWithinAt ℝ ∞ f quadrant y) →
    ∃ g : (ℝ × ℝ) → (Fin n → ℝ),
      (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y) ∧ g =ᶠ[𝓝[quadrant] x] f

end Specs.IndexGeometry.TOP08.Whitney

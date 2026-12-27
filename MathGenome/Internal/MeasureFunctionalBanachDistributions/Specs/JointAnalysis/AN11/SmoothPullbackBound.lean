import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C05_01
import Mathlib.Topology.OpenPartialHomeomorph.IsImage

open MeasureTheory P102.U4
open scoped ContDiff ENNReal

namespace JointAnalysis.AN11.Expected

def smoothPullbackBound : Prop :=
  ∀ {n : ℕ}, 1 ≤ n →
    ∀ e : OpenPartialHomeomorph (Space (n+1)) (Space (n+1)),
    ContDiffOn ℝ ∞ e e.source → ContDiffOn ℝ ∞ e.symm e.target →
    ∀ χ : Space (n+1) → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ e.source →
    ∀ (𝕜 : Type) [RCLike 𝕜] (m : ℕ), 1 ≤ m → ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ⊤ →
    ∃ C : ℝ, ∀ (f : WholeTests (n+1) 𝕜) (u : Sobolev (d := n+1) 𝕜 ⊤ m p),
      sobolevUnderlying u =ᵐ[volume] ⇑f → ∃ v : Sobolev (d := n+1) 𝕜 ⊤ m p,
        (sobolevUnderlying v =ᵐ[volume] fun x => χ x • f (e x)) ∧ ‖v‖ ≤ C * ‖u‖

end JointAnalysis.AN11.Expected

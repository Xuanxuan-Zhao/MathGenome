import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRegime
import Mathlib.Topology.Algebra.InfiniteSum.Real

open Filter Set
open scoped BigOperators

namespace Specs.YeChenExp.MNonsummability

/-- In the setting of Proposition 14.2, return times escape every finite prefix
as the record radius shrinks. Arbitrarily late returns to zero have two-sided
derivative bounds, and the reciprocal-derivative partial sums tend to infinity. -/
def reciprocalDerivative_diverges_type : Prop :=
  ∀ (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ),
    MRegime.MRegime c μ → CPuzzleDef.PuzzleBoundary c Γ →
    ∃ L C : ℝ, 0 < L ∧ 0 < C ∧
      (∀ N : ℕ, ∃ δ : ℝ, 0 < δ ∧
        ∀ (r : ℝ) (d : ℕ), r < δ → 1 ≤ d → ‖Exp.a c d‖ ≤ C * r → N < d) ∧
      (∀ (N : ℕ) (ε : ℝ), 0 < ε →
        ∃ d : ℕ, N < d ∧ ‖Exp.a c d‖ < ε ∧
          L ≤ ‖Exp.D c d‖ ∧ ‖Exp.D c d‖ ≤ C ∧ C⁻¹ ≤ ‖Exp.D c d‖⁻¹) ∧
      Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n, ‖Exp.D c (j + 1)‖⁻¹) atTop atTop

end Specs.YeChenExp.MNonsummability

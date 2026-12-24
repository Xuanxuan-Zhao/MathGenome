import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRegime
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MSingularSet

open Filter Set
open scoped Topology

namespace Specs.YeChenExp.MSmallDerivative

open Exp Limits Scales MRegime CPuzzleDef MRescale MSingularSet

/-- Countability of the boundary points for which every positive representative
through the cutoff has derivative tending to zero along the fixed ultrafilter. -/
def small_derivative_boundary_countable_type : Prop :=
  ∀ (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ) (U : FreeUltrafilter)
    (r : ℕ → ℝ) (δ : ℝ) (n : ℕ → ℕ),
    MRegime c μ → PuzzleBoundary c Γ → IsScale U r → 0 < δ →
    (∀ᶠ k in freeFilter U, n k ≤ cutoffTime c r δ k) →
    {ζ ∈ frontier (singularComplementComponent c U r n) |
      ∀ j : ℕ → ℕ,
        (∀ᶠ k in freeFilter U, 1 ≤ j k ∧ j k ≤ n k) →
        Tendsto (rescaledOrbit c r j) (freeFilter U) (𝓝 ζ) →
        Tendsto (fun k => ‖D c (j k)‖) (freeFilter U) (𝓝 0)}.Countable

end Specs.YeChenExp.MSmallDerivative

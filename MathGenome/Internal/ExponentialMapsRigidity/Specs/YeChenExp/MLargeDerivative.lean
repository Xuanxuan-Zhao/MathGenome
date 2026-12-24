import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRegime
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MSingularSet

open Filter Set
open scoped Topology

namespace Specs.YeChenExp.MLargeDerivative

open Base Exp Limits MRegime MRescale MSingularSet Scales

/-- The common rescaled disk and the quarter-theorem bound for a representative
of a boundary point in the proof of Theorem 15.3. -/
def boundary_representative_estimates_type : Prop :=
  ∀ (c : ℂ) (μ : ℂ → ℂ), MRegime.MRegime c μ →
    ∃ κ : ℝ, 0 < κ ∧
      ∀ (U : FreeUltrafilter) (r : ℕ → ℝ) (δ : ℝ) (n j : ℕ → ℕ)
        (ζ : ℂ),
        IsScale U r → 0 < δ →
        (∀ᶠ k in freeFilter U, n k ≤ cutoffTime c r δ k) →
        ζ ∈ frontier (singularComplementComponent c U r n) →
        (∀ᶠ k in freeFilter U, 1 ≤ j k ∧ j k ≤ n k) →
        Tendsto (rescaledOrbit c r j) (freeFilter U) (𝓝 ζ) →
        ∀ᶠ k in freeFilter U,
          UnivalentOn (disk 0 (κ * δ)) (rescaledIterate c r j k) ∧
          0 ∉ rescaledIterate c r j k '' disk 0 (κ * δ) ∧
          ‖D c (j k)‖ ≤ 4 * ‖rescaledOrbit c r j k‖ / (κ * δ)

/-- For fixed cutoff data, each group of boundary points with a bounded
center and a representative of positive limiting slope is finite. -/
def finite_boundary_large_derivative_type : Prop :=
  ∀ (c : ℂ) (μ : ℂ → ℂ) (U : FreeUltrafilter) (r : ℕ → ℝ)
    (δ : ℝ) (n : ℕ → ℕ) (M K : ℕ),
    MRegime.MRegime c μ → IsScale U r → 0 < δ → 1 ≤ M → 1 ≤ K →
    (∀ᶠ k in freeFilter U, n k ≤ cutoffTime c r δ k) →
    {ζ : ℂ | ζ ∈ frontier (singularComplementComponent c U r n) ∧
      ‖ζ‖ ≤ (M : ℝ) ∧ ∃ (j : ℕ → ℕ) (d : ℝ),
        (∀ᶠ k in freeFilter U, 1 ≤ j k ∧ j k ≤ n k) ∧
        Tendsto (rescaledOrbit c r j) (freeFilter U) (𝓝 ζ) ∧
        Tendsto (fun k => ‖D c (j k)‖) (freeFilter U) (𝓝 d) ∧
        1 / (K : ℝ) ≤ d}.Finite

end Specs.YeChenExp.MLargeDerivative

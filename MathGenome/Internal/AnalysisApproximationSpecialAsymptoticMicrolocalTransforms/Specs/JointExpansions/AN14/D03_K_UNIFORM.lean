import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.DebyeLaplace

open Filter Set Metric Topology
open scoped ContDiff
noncomputable section
namespace JointExpansions.AN14.DebyeLaplace

def displacement (X : E → E) (w : ℝ) := coord (X (coord.symm w))

namespace Specs

def correction : Prop := ∀ (z : ℝ) (X : E → E), 0 < z → X 0 = 0 →
  (∀ᶠ u in 𝓝 (0 : E), ContDiffAt ℝ ∞ X u ∧ shifted z (X u) = eta z + ‖u‖^2/2) →
  (∃ W : E → E, W 0 = 0 ∧ fderiv ℝ W 0 = Real.sqrt (d z) • ContinuousLinearMap.id ℝ E ∧
    ∀ᶠ u in 𝓝 (0 : E), W (X u) = u) →
  let g := deriv (displacement X)
  g 0 = (Real.sqrt (d z))⁻¹ ∧
  deriv (deriv g) 0 / (2 * g 0) = (5 - 3 * d z ^ 2) / (24 * d z ^ 3) ∧
  Laplacian.laplacian (jac X) 0 = Complex.ofReal (deriv (deriv g) 0)

def k_uniform : Prop := uniform ∧
  ∀ a b : ℝ, 0 < a → ∃ C > (0 : ℝ), ∀ᶠ ν : ℝ in atTop, ∀ z ∈ Icc a b,
    ∃ e : ℂ, ‖e‖ ≤ C / ν^2 ∧
      besselK ν (↑(ν*z) : ℂ) = lead ν z •
        (1 + Complex.ofReal ((5 - 3 * d z ^ 2) / (24 * ν * d z ^ 3)) + e)

end Specs
end JointExpansions.AN14.DebyeLaplace

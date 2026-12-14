import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ModelFunctions
import Mathlib.Analysis.Calculus.ContDiff.Defs

set_option autoImplicit false

open Set
open scoped ContDiff

namespace Specs.Geo0701.C0404

/-- Comparison with the solution of the Dirichlet problem on the closed interval.
An upper support agrees at the contact point and lies above the continuous
function on a neighborhood of that point. -/
def intervalComparisonType : Prop :=
  ∀ (k L : ℝ) (u w : ℝ → ℝ),
    L ∈ ModelFunctions.comparisonIntervalValue k →
    ContinuousOn u (Icc 0 L) →
    ContinuousOn w (Icc 0 L) →
    w 0 = u 0 →
    w L = u L →
    DifferentiableOn ℝ w (Ioo 0 L) →
    DifferentiableOn ℝ (deriv w) (Ioo 0 L) →
    (∀ t ∈ Ioo 0 L, deriv (deriv w) t + k * w t = 1) →
    (∀ t ∈ Ioo 0 L, ∀ η > (0 : ℝ),
      ∃ (h : ℝ → ℝ) (V : Set ℝ), IsOpen V ∧ t ∈ V ∧ ContDiffOn ℝ ∞ h V ∧
        h t = u t ∧ (∀ x ∈ V, u x ≤ h x) ∧ deriv (deriv h) t + k * h t ≤ 1 + η) →
    ∀ t ∈ Icc 0 L, w t ≤ u t

end Specs.Geo0701.C0404

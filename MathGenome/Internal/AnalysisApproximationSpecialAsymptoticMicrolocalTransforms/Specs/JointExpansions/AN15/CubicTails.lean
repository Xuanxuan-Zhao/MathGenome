import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.CubicData
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Calculus.ContDiff.Basic

open Filter Topology Set
open scoped ContDiff
noncomputable section
namespace Specs.JointExpansions.AN15

def cubicTails : Prop :=
  ∀ (χ : ℝ → ℂ) (R r Z : ℝ), 0 < r → r < R → Z < r^2 →
    ContDiff ℝ ∞ χ → tsupport χ ⊆ Ioo (-R) R →
    (∀ t, |t| ≤ r → χ t = 1) →
    ∀ k : ℕ, k ≤ 1 → ∀ M : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ ζ L : ℝ, |ζ| ≤ Z → 1 ≤ L →
    let f := fun t : ℝ => Complex.exp (Complex.I * L * realCubicPhase ζ t) *
      ((1 - χ t) * (t : ℂ)^k)
    ∃ a b : ℂ,
      Tendsto (fun u => ∫ t in u..(0 : ℝ), f t) atBot (𝓝 a) ∧
      Tendsto (fun u => ∫ t in (0 : ℝ)..u, f t) atTop (𝓝 b) ∧
      ‖a‖ + ‖b‖ ≤ C / L^M

end Specs.JointExpansions.AN15

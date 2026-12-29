import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.D01_CUBIC_DIVISION
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.D01_AIRY_MOMENTS

open Set MeasureTheory Complex
open scoped ContDiff
open JointExpansions.AN15.Airy
noncomputable section
namespace Specs.JointExpansions.AN15
open Division

def airyPair (a b : ℂ) (z L : ℝ) : ℂ :=
  a * (2 * Real.pi * (L ^ (-(1/3 : ℝ)) : ℝ) * Ai (-(L ^ (2/3 : ℝ) * z : ℝ))) +
  b * (-2 * Real.pi * I * (L ^ (-(2/3 : ℝ)) : ℝ) * deriv Ai (-(L ^ (2/3 : ℝ) * z : ℝ)))

def cubicExpansion : Prop :=
  ∀ (R η r Z : ℝ) (a : ℂ × ℂ → ℂ) (χ : ℝ → ℂ),
  0 < r → r < R → 0 ≤ Z → Z < η → Z < r^2 →
  AnalyticOnNhd ℂ a (domain R η) → ContDiff ℝ ∞ χ →
  tsupport χ ⊆ Ioo (-R) R → (∀ t, |t| ≤ r → χ t = 1) →
  ∃ d : ℝ, Z < d ∧ d < η ∧ d < R^2 ∧
  ∃ (f : ℕ → ℂ × ℂ → ℂ) (A B : ℕ → ℂ → ℂ) (H : ℕ → ℂ × ℂ → ℂ),
    f 0 = a ∧ (∀ j : ℕ, AnalyticOnNhd ℂ (f j) (domain R d) ∧
      step R d (f j) (A j) (B j) (H j) ∧
      ∀ p : ℂ × ℂ, f (j+1) p = deriv (fun t => H j (t,p.2)) p.1) ∧
    ∀ N : ℕ, 1 ≤ N → ∃ C : ℝ, 0 ≤ C ∧ ∀ z L : ℝ, |z| ≤ Z → 1 ≤ L →
      ‖(∫ t : ℝ, exp (I * L * realCubicPhase z t) * (χ t * a (t,z))) -
        ∑ j ∈ Finset.range N, (I / L)^j * airyPair (A j z) (B j z) z L‖ ≤
          C / L^N * L ^ (-1 / 3 : ℝ)

end Specs.JointExpansions.AN15

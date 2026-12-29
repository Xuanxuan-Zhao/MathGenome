import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.BesselAction
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.BesselLocalization
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.AiryData

open Complex
open JointExpansions.AN15.Airy
namespace Specs.JointExpansions.AN14
open AN15

/-- The positive fourth root is characterized by positivity and its fourth power.
The error bound holds for every positive integer order. -/
def besselFoldType : Prop :=
  ∃ (δ : ℝ) (Z : ℝ → ℝ) (a b : ℕ → ℝ → ℝ), 0 < δ ∧
    Z 1 = 0 ∧ HasDerivAt Z besselScale 1 ∧ a 0 1 = besselScale ∧
    (∀ z : ℝ, |z-1| < 2*δ →
      AnalyticAt ℝ Z z ∧
      (1 < z → 0 < Z z ∧
        2/3 * Real.sqrt (Z z)^3 = Real.sqrt (z^2-1) - Real.arccos (1/z)) ∧
      (z < 1 → Z z < 0 ∧
        2/3 * Real.sqrt (-Z z)^3 = Real.arcosh (1/z) - Real.sqrt (1-z^2)) ∧
      (∀ j, AnalyticAt ℝ (a j) z ∧ AnalyticAt ℝ (b j) z) ∧
      b 0 z = 0 ∧ 0 < a 0 z ∧ (z ≠ 1 → a 0 z ^ 4 = 4 * Z z / (z^2 - 1))) ∧
    ∀ N : ℕ, 1 ≤ N → ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (z : ℝ), 0 < n → |z-1| ≤ δ →
      let L : ℝ := n
      let x : ℂ := ↑(-(L ^ (2/3 : ℝ) * Z z) : ℝ)
      ‖besselJ n (n * (z : ℂ)) -
        ∑ j ∈ Finset.range N, (I / (L : ℂ))^j *
          (↑(a j z) * ↑(L ^ (-(1/3 : ℝ)) : ℝ) * Ai x -
           I * ↑(b j z) * ↑(L ^ (-(2/3 : ℝ)) : ℝ) * deriv Ai x)‖ ≤
        C / L^N * L ^ (-1 / 3 : ℝ)

end Specs.JointExpansions.AN14

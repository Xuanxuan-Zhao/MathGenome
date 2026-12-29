import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.SlitLogGamma
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

open Complex
namespace JointExpansions.AN14.Specs

def complexStirling : Prop :=
  DifferentiableOn ℂ slitLogGamma slitPlane ∧
  (∀ z ∈ slitPlane, exp (slitLogGamma z) = Gamma z) ∧
  (∀ x : ℝ, 0 < x → (slitLogGamma x).im = 0) ∧
  ∀ δ : ℝ, 0 < δ → δ < Real.pi → ∃ C : ℝ, 0 < C ∧
    ∀ z : ℂ, 0 < ‖z‖ → |arg z| ≤ Real.pi - δ →
      ‖slitLogGamma z - ((z - 1/2) * log z - z + (Real.log (2 * Real.pi) : ℂ) / 2 +
        1/(12*z))‖ ≤ C / ‖z‖^3

def gammaRatioSector : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < Real.pi →
  ∀ A B : Set ℂ, IsCompact A → IsCompact B →
  ∃ C R : ℝ, 0 < C ∧ 0 < R ∧
    ∀ z : ℂ, R ≤ ‖z‖ → |arg z| ≤ Real.pi - δ →
    ∀ a ∈ A, ∀ b ∈ B, ∃ e : ℂ, ‖e‖ ≤ C / ‖z‖ ∧
      Gamma (z+a) / Gamma (z+b) = z ^ (a-b) * (1+e)

end JointExpansions.AN14.Specs

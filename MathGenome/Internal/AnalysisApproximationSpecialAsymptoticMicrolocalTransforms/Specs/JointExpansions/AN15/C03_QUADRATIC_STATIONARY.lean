import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.FresnelMultiplier
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.FourierMoments

open Complex MeasureTheory
open scoped Real ContDiff
namespace JointExpansions.AN15
open JointExpansions.AN19

/-- The explicit remainder estimate holds on the entire positive half-line. -/
def Expected.quadraticStationary : Prop :=
  ∀ {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ), H.IsHermitian → H.det ≠ 0 →
  ∀ b : E d → ℂ, ContDiff ℝ ∞ b → HasCompactSupport b →
  ∀ N : ℕ, 1 ≤ N → ∀ l : ℝ, 0 < l → ∃ R : ℂ,
    (∫ y, exp (I * l * ↑(dot y (H.toEuclideanLin y)) / 2) * b y) =
    (↑((2 * π / l) ^ ((d : ℝ) / 2) : ℝ) *
      exp (I * π * ↑(hessianSignature H) / 4) / ↑(Real.sqrt |H.det|)) *
    ((∑ j ∈ Finset.range N, (I / 2) ^ j / (j.factorial * (l : ℂ) ^ j) *
       quadraticOpIterate H j b 0) + R) ∧
    ‖R‖ ≤ ((2 * π) ^ d)⁻¹ / (2 ^ N * N.factorial) * (l ^ N)⁻¹ *
      ‖(H⁻¹).toEuclideanLin.toContinuousLinearMap‖ ^ N *
      ∫ ξ : E d, ‖ξ‖ ^ (2 * N) * ‖fourier b ξ‖

end JointExpansions.AN15

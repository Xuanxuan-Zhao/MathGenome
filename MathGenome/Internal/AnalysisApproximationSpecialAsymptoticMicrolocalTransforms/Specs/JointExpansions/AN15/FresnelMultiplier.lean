import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.QuadraticData
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Basic.Real.Sign
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Complex MeasureTheory
open scoped Real ContDiff
namespace JointExpansions.AN15
open JointExpansions.AN19

def Expected.fresnelMultiplier : Prop :=
  ∀ {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ), H.IsHermitian → H.det ≠ 0 →
  ∀ b : E d → ℂ, ContDiff ℝ ∞ b → HasCompactSupport b →
  ∀ l : ℝ, 0 < l →
    (∫ y, exp (I * l * ↑(dot y (H.toEuclideanLin y)) / 2) * b y) =
    (↑((2 * π / l) ^ ((d : ℝ) / 2) : ℝ) *
      exp (I * π * ↑(hessianSignature H) / 4) / ↑(Real.sqrt |H.det|)) *
    (((2 * (π : ℂ)) ^ d)⁻¹ *
      ∫ ξ, fourier b ξ * exp (-I * ↑(dot ξ ((H⁻¹).toEuclideanLin ξ)) / (2 * l)))

end JointExpansions.AN15

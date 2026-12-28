import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.Determinant

noncomputable section
open Complex
open scoped ComplexConjugate
namespace FourVolumeAnalysis.AN04.DilatationAlgebra

abbrev coeffA (L : ℂ →L[ℝ] ℂ) := (L 1 - I * L I) / 2
abbrev coeffB (L : ℂ →L[ℝ] ℂ) := (L 1 + I * L I) / 2

namespace Expected

def decomposition : Prop := ∀ (L : ℂ →L[ℝ] ℂ) (z : ℂ),
  L z = coeffA L * z + coeffB L * conj z

def operatorNorm : Prop := ∀ L : ℂ →L[ℝ] ℂ, ‖L‖ = ‖coeffA L‖ + ‖coeffB L‖

def determinant : Prop := ∀ L : ℂ →L[ℝ] ℂ,
  LinearMap.det L.toLinearMap = ‖coeffA L‖ ^ 2 - ‖coeffB L‖ ^ 2

def dilatation_iff : Prop := ∀ (L : ℂ →L[ℝ] ℂ) (K : ℝ), 1 ≤ K →
  (‖L‖ ^ 2 ≤ K * LinearMap.det L.toLinearMap ↔
    ‖coeffB L‖ ≤ (K - 1) / (K + 1) * ‖coeffA L‖)

end Expected
end FourVolumeAnalysis.AN04.DilatationAlgebra

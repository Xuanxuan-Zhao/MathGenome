import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.ShiftSpectrum
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
namespace FourVolumeAnalysis.AN09

abbrev ComplexPlane2 := EuclideanSpace ℂ (Fin 2)

/-- The matrix with only the upper right entry M possibly nonzero. -/
def nilpotentMatrix (M : ℝ) : ComplexPlane2 →L[ℂ] ComplexPlane2 :=
  (EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)).smulRight
    (EuclideanSpace.single 0 (M : ℂ))

def ShiftSpec.shiftAndNilpotent : Prop :=
  ShiftSpec.shiftInterior ∧ ShiftSpec.shiftCircle ∧ ShiftSpec.shiftExterior ∧
  ∀ M : ℝ, 0 < M →
    let N := nilpotentMatrix M
    (∀ x : ComplexPlane2, N x 0 = (M : ℂ) * x 1 ∧ N x 1 = 0) ∧
    N ^ 2 = 0 ∧ spectrum ℂ N = {0} ∧
    ∀ z : ℂ, z ≠ 0 →
      resolvent N z = z⁻¹ • (1 : ComplexPlane2 →L[ℂ] ComplexPlane2) + (z⁻¹)^2 • N ∧
      M / ‖z‖^2 ≤ ‖resolvent N z‖

end FourVolumeAnalysis.AN09

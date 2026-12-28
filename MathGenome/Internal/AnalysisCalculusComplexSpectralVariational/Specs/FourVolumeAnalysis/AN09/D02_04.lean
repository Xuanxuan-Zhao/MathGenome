import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.Shift
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.Dilation

noncomputable section
namespace FourVolumeAnalysis.AN09

abbrev BilateralShiftSpace := lp (fun _ : ℤ => ℂ) 2

def ShiftSpec.bilateralDilation : Prop :=
  ∃ (j : ShiftSpace →ₗᵢ[ℂ] BilateralShiftSpace)
    (U : BilateralShiftSpace ≃ₗᵢ[ℂ] BilateralShiftSpace),
    (∀ (x : ShiftSpace) (n : ℕ), j x n = x n) ∧
    (∀ (x : ShiftSpace) (n : ℤ), n < 0 → j x n = 0) ∧
    (∀ n : ℤ, U (lp.single 2 n 1) = lp.single 2 (n+1) 1) ∧
    MinimalUnitaryPowerDilationValue forwardShift j U ∧
    ∀ x : ShiftSpace, j.toContinuousLinearMap.adjoint (U.symm (j x)) =
      forwardShift.adjoint x

end FourVolumeAnalysis.AN09

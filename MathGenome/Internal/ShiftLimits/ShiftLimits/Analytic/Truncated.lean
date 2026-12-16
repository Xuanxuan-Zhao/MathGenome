import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Analytic.Truncated
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticLocal

namespace ShiftLimits.Analytic.Truncated

open OrdinaryV89

noncomputable section

def psi : Spec.psiType := SexticRows.psi
def weight : Spec.weightType := SexticRows.weight
def P : Spec.pType := SexticRows.P
def T : Spec.tType := SexticRows.T

theorem truncated_estimate : Spec.truncatedEstimate :=
  SexticLocal.truncated_estimate

theorem dual_estimate : Spec.dualEstimate :=
  SexticLocal.dual_estimate

theorem flat_estimate : Spec.flatEstimate := SexticFlat.flat

theorem large_factor_estimate : Spec.largeFactorEstimate := SexticFlat.large_factor

theorem weight_norm : Spec.weightNorm := SexticRowInversion.weight_norm_le_one

theorem weight_one : Spec.weightOne := SexticRowInversion.weight_one

theorem weight_mul : Spec.weightMul := SexticRowInversion.weight_mul

theorem completion : Spec.completion := SexticRowInversion.completed_row

theorem mobius_inversion : Spec.mobiusInversion := SexticRowInversion.mobius_inversion

theorem finite_support : Spec.finiteSupport := SexticRowInversion.row_sums_finite

theorem reflection : Spec.reflection := SexticSingleRow.reflection

theorem sharp_estimate : Spec.sharpEstimate := SexticSingleRow.sharp_estimate

theorem reflected_blocks : Spec.reflectedBlocks := SexticReflectedBlocks.blocks

theorem quadratic_kernel_estimate : Spec.quadraticKernelEstimate := SexticQuadraticKernel.estimate

theorem completed_estimate : Spec.completedEstimate := SexticSmallCompleted.completed_estimate

end

end ShiftLimits.Analytic.Truncated

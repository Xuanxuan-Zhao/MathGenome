import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.E2Model
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.SimultaneousModel

namespace ArithmeticShiftLaws.E2Model

open E2ModelSpec
open ComplexShiftLimits.Companion

noncomputable section

def integerMean : integerMeanType := E2ModelSpec.integerMean
def error : errorType := E2ModelSpec.error

theorem tieRule_exists : tieRuleExistsStatement :=
  SimultaneousModel.tieRule_exists

theorem selected_model : selectedModelStatement :=
  SimultaneousModel.selected_model

/-- Appendix E.1(ii) uses NT-LU Theorem 11.1, with the analytic dependence
on NT-LU Theorem M.2 described in the source. -/
theorem coefficient_bound : coefficientBoundStatement :=
  SimultaneousModel.coefficient_bound

theorem mean_bound : meanBoundStatement :=
  SimultaneousModel.mean_bound

theorem mean_along_sequences : meanAlongSequencesStatement :=
  SimultaneousModel.mean_along_sequences

theorem rough_bound : roughBoundStatement :=
  SimultaneousModel.rough_bound

theorem staircase : staircaseStatement :=
  SimultaneousModel.staircase

theorem integer_mean_eq : integerMeanEqStatement :=
  SimultaneousModel.integer_mean_eq

theorem error_finite_nonnegative : errorFiniteNonnegativeStatement :=
  SimultaneousModel.error_finite_nonnegative

theorem error_tendsto_zero : errorTendstoZeroStatement :=
  SimultaneousModel.error_tendsto_zero

end

end ArithmeticShiftLaws.E2Model

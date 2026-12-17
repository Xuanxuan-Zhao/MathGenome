import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.D6Sampling
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.DivisorSampling

namespace ArithmeticShiftLaws.D6Sampling

universe u

open D6SamplingSpecs

theorem gateConstantFormula : gateConstantFormulaStatement := by
  intro lambda r
  exact ⟨rfl, rfl⟩

theorem balancedPartitions : balancedPartitionsStatement :=
  ComplexShiftLimits.Companion.DivisorSampling.balancedPartitions

theorem extraFactors : extraFactorsStatement :=
  ComplexShiftLimits.Companion.DivisorSampling.extraFactors

theorem pullGate : pullGateStatement :=
  ComplexShiftLimits.Companion.DivisorSampling.pullGate

theorem badCentres : badCentresStatement :=
  ComplexShiftLimits.Companion.DivisorSampling.badCentres

theorem fixedObservable : fixedObservableStatement.{u} :=
  ComplexShiftLimits.Companion.DivisorSampling.fixedObservable

theorem samplingLaws : samplingLawsStatement.{u} :=
  ComplexShiftLimits.Companion.DivisorSampling.samplingLaws

theorem varyingGate : varyingGateStatement.{u} :=
  ComplexShiftLimits.Companion.DivisorSampling.varyingGate

end ArithmeticShiftLaws.D6Sampling

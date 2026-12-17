import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.WeightedCoding
import MathGenome.Internal.ShiftLimits.ShiftLimits.Coding.Weighted
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingToL1

namespace ComplexShiftLimits.Companion.WeightedCoding

open OrdinaryV89

universe u

theorem weighted : WeightedCodingSpec.weightedStatement.{u} :=
  ShiftLimits.Coding.Weighted.weighted

theorem weightMass : WeightedCodingSpec.weightMassStatement.{u} := by
  intro Ω _ P N D
  exact (CodingBounds.integral_weight D.law D.w₀).1

theorem absoluteError_le_sqrt : WeightedCodingSpec.absoluteErrorBound.{u} :=
  CodingToL1.absoluteError_le_sqrt

theorem absoluteCode_of_squaredCode : WeightedCodingSpec.absoluteCodeConversion.{u} :=
  CodingToL1.absoluteCode_of_squaredCode

end ComplexShiftLimits.Companion.WeightedCoding

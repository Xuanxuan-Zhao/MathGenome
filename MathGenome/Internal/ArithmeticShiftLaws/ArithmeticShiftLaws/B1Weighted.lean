import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.B1Weighted
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.WeightedCoding

namespace ArithmeticShiftLaws.B1Weighted

open ComplexShiftLimits.Companion

universe u

theorem weighted : B1WeightedSpecs.weightedStatement.{u} := by
  obtain ⟨κ, hκ, hcode⟩ := WeightedCoding.weighted.{u}
  refine ⟨κ, hκ, ?_⟩
  intro Ω _ P O hseeds
  obtain ⟨length, D, hD⟩ := hcode O hseeds
  exact ⟨length, D, hD, WeightedCoding.absoluteCode_of_squaredCode O D κ hD⟩

theorem weightMass : B1WeightedSpecs.weightMassStatement.{u} :=
  WeightedCoding.weightMass

theorem absoluteError_le_sqrt : B1WeightedSpecs.absoluteErrorBound.{u} :=
  WeightedCoding.absoluteError_le_sqrt

end ArithmeticShiftLaws.B1Weighted

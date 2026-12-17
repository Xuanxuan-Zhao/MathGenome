import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.D5Counting
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.EligibleCount

namespace ArithmeticShiftLaws.D5Counting

open ComplexShiftLimits.Companion

theorem countMoments : D5CountingSpecs.countMomentsStatement :=
  EligibleCount.countMoments

theorem intervalMass : D5CountingSpecs.intervalMassStatement :=
  EligibleCount.intervalMass

theorem centreData : D5CountingSpecs.centreDataStatement :=
  EligibleCount.centreData

theorem tailBounds : D5CountingSpecs.tailBoundsStatement :=
  EligibleCount.tailBounds

theorem centreCounting : D5CountingSpecs.centreCountingStatement :=
  EligibleCount.centreCounting

end ArithmeticShiftLaws.D5Counting

import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Counts.Marks

namespace ShiftLimits

noncomputable section

abbrev PrimeCountVector := @MarksSpec.PrimeCountVector
abbrev MarkVector := @MarksSpec.MarkVector
abbrev MarkCovariance := @MarksSpec.MarkCovariance

abbrev primesUpTo := @MarksSpec.primesUpTo
abbrev countBinsUnion := @MarksSpec.countBinsUnion
abbrev reciprocalPrimeMass := @MarksSpec.reciprocalPrimeMass
abbrev CountData := @MarksSpec.CountData

abbrev maxPrimeMarkNorm := @MarksSpec.maxPrimeMarkNorm
abbrev primeMarkSecondMoment := @MarksSpec.primeMarkSecondMoment
abbrev MarkData := @MarksSpec.MarkData

abbrev primeCount := @MarksSpec.primeCount
abbrev countVector := @MarksSpec.countVector
abbrev totalPrimeCount := @MarksSpec.totalPrimeCount
abbrev centeredMarkSum := @MarksSpec.centeredMarkSum

abbrev extendObservation := @MarksSpec.extendObservation
abbrev countRow := @MarksSpec.countRow
abbrev markRow := @MarksSpec.markRow
abbrev shiftedCountMarks := @MarksSpec.shiftedCountMarks
abbrev markGaussian := @MarksSpec.markGaussian

abbrev distinctPrimeCount := @MarksSpec.distinctPrimeCount
abbrev largestPrimeFactor := @MarksSpec.largestPrimeFactor

@[simp]
theorem largestPrimeFactor_one : largestPrimeFactor 1 = 1 := by
  simp [largestPrimeFactor, MarksSpec.largestPrimeFactor]

end

end ShiftLimits

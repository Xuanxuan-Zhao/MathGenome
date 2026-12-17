import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.ArrayData

namespace ComplexShiftLimits.Companion.ArrayData

noncomputable section

abbrev PeriodicWeight := ArrayDataSpec.PeriodicWeight
abbrev weightAt := @ArrayDataSpec.weightAt
abbrev weightedCorrelation := @ArrayDataSpec.weightedCorrelation
abbrev dilationError := ArrayDataSpec.dilationError
abbrev ArrayHypothesis := @ArrayDataSpec.ArrayHypothesis
abbrev TransferHypotheses := @ArrayDataSpec.TransferHypotheses
abbrev firstSite := @ArrayDataSpec.firstSite
abbrev windowAverage := ArrayDataSpec.windowAverage
abbrev firstWindowAverage := @ArrayDataSpec.firstWindowAverage

theorem weightAtPeriodic : ArrayDataSpec.weightAtPeriodicStatement := by
  intro d ψ n
  have h : ((n + ((d : ℕ) : ℤ) : ℤ) : ZMod (d : ℕ)) = (n : ZMod (d : ℕ)) := by
    simp
  unfold ArrayDataSpec.weightAt
  simp only [h]

theorem weightAtZero : ArrayDataSpec.weightAtZeroStatement := by
  intro d ψ
  simp [ArrayDataSpec.weightAt, OrdinaryV89.AffineRecords.positiveRepresentative]

end

end ComplexShiftLimits.Companion.ArrayData

import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.CharacterPhase
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.APhaseEstimates

namespace ArithmeticShiftLaws

noncomputable section

/-- The weighted phase correlation with the circle extension at signed shifts. -/
abbrev weightedPhaseCorrelation := @APhaseEstimatesSpec.weightedPhaseCorrelation

/-- Arithmetic hypothesis (I) from the classification by conditional sampling. -/
abbrev PhaseInverseEstimate := APhaseEstimatesSpec.PhaseInverseEstimate

/-- Arithmetic hypothesis (L) from the classification by conditional sampling. -/
abbrev PhaseResidualFactorization := APhaseEstimatesSpec.PhaseResidualFactorization

end

end ArithmeticShiftLaws

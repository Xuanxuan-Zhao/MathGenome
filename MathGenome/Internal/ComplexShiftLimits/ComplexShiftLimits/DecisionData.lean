import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.DecisionData

namespace ComplexShiftLimits

noncomputable section

abbrev CompactMarkedPart := DecisionDataSpec.CompactMarkedPart
abbrev markEnergyMeasure := DecisionDataSpec.markEnergyMeasure
abbrev HasWeakMeasureLimit := @DecisionDataSpec.HasWeakMeasureLimit

abbrev ResidualMarkData := DecisionDataSpec.ResidualMarkData

namespace ResidualMarkData

export DecisionDataSpec.ResidualMarkData (mk intensity jump rotation threshold)

end ResidualMarkData

abbrev IsResidualMarkData := DecisionDataSpec.IsResidualMarkData
abbrev IsDecisionResidualLaw := DecisionDataSpec.IsDecisionResidualLaw

abbrev PoweredDecisionData := DecisionDataSpec.PoweredDecisionData

namespace PoweredDecisionData

export DecisionDataSpec.PoweredDecisionData (fixed moving)

end PoweredDecisionData

abbrev IsPoweredDecisionData := DecisionDataSpec.IsPoweredDecisionData
abbrev IsNegativePowerDecision := DecisionDataSpec.IsNegativePowerDecision
abbrev decidedPowers := DecisionDataSpec.decidedPowers
abbrev IsSimultaneousPowerDecision := DecisionDataSpec.IsSimultaneousPowerDecision
abbrev signedDecidedPowers := DecisionDataSpec.signedDecidedPowers
abbrev firstDecidedPower := DecisionDataSpec.firstDecidedPower
abbrev IsDecisionNoiseLaw := DecisionDataSpec.IsDecisionNoiseLaw
abbrev predictedPoweredMarkedLaw := DecisionDataSpec.predictedPoweredMarkedLaw
abbrev predictedPoweredLaw := DecisionDataSpec.predictedPoweredLaw

end
end ComplexShiftLimits

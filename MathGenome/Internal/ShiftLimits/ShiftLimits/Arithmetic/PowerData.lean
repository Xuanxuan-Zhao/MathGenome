import MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.Phase
import MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.Lifting
import MathGenome.Internal.ShiftLimits.ShiftLimits.Entropy.Arc
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Arithmetic.PowerData

namespace ShiftLimits

noncomputable section

abbrev TwistBounds := PowerDataSpec.TwistBounds
abbrev PowerApproximation := PowerDataSpec.PowerApproximation
abbrev AdmissiblePower := PowerDataSpec.AdmissiblePower
abbrev PositivePowerData := PowerDataSpec.PositivePowerData
abbrev PowerData := PowerDataSpec.PowerData

abbrev selectedPower := @PowerDataSpec.selectedPower
abbrev selectedCutoffs := @PowerDataSpec.selectedCutoffs
abbrev powerBackground := @PowerDataSpec.powerBackground
abbrev powerResidual := @PowerDataSpec.powerResidual
abbrev phasePrefixLaw := PowerDataSpec.phasePrefixLaw
abbrev powerNoiseLaw := @PowerDataSpec.powerNoiseLaw

abbrev ArithmeticEntropyBound := @PowerDataSpec.ArithmeticEntropyBound
abbrev ArithmeticEntropyCriterion := PowerDataSpec.ArithmeticEntropyCriterion
abbrev MomentInverseCondition := PowerDataSpec.MomentInverseCondition
abbrev RowIndependenceCondition := PowerDataSpec.RowIndependenceCondition

end

end ShiftLimits

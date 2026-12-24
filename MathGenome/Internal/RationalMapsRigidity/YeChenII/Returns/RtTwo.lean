import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtTwo

namespace YeChenII

@[inherit_doc RtTwoSpec.AffineReturnMap]
abbrev AffineReturnMap := RtTwoSpec.AffineReturnMap

@[inherit_doc RtTwoSpec.fixedReturnFilter]
abbrev fixedReturnFilter := RtTwoSpec.fixedReturnFilter

@[inherit_doc RtTwoSpec.FixedReturnSetup]
abbrev FixedReturnSetup := RtTwoSpec.FixedReturnSetup

@[inherit_doc RtTwoSpec.successiveReturnFilter]
abbrev successiveReturnFilter := RtTwoSpec.successiveReturnFilter

@[inherit_doc RtTwoSpec.SuccessiveReturnSetup]
abbrev SuccessiveReturnSetup := RtTwoSpec.SuccessiveReturnSetup

@[inherit_doc RtTwoSpec.ReturnTimes]
abbrev ReturnTimes := RtTwoSpec.ReturnTimes

abbrev returnGCD := RtTwoSpec.returnGCD

abbrev returnDenominator := RtTwoSpec.returnDenominator

abbrev returnNumerator := RtTwoSpec.returnNumerator

@[inherit_doc RtTwoSpec.returnStep]
noncomputable abbrev returnStep := RtTwoSpec.returnStep

@[inherit_doc RtTwoSpec.returnChart]
noncomputable abbrev returnChart := RtTwoSpec.returnChart

@[inherit_doc RtTwoSpec.normalizedReturnDomain]
noncomputable abbrev normalizedReturnDomain := RtTwoSpec.normalizedReturnDomain

@[inherit_doc RtTwoSpec.normalizedReturn]
noncomputable abbrev normalizedReturn := RtTwoSpec.normalizedReturn

@[inherit_doc RtTwoSpec.TwoReturnConvergence]
abbrev TwoReturnConvergence := @RtTwoSpec.TwoReturnConvergence

@[inherit_doc RtTwoSpec.EarlierReturnDisplacement]
abbrev EarlierReturnDisplacement := RtTwoSpec.EarlierReturnDisplacement

@[inherit_doc RtTwoSpec.carryQuotient]
abbrev carryQuotient := RtTwoSpec.carryQuotient

abbrev carryRemainder := RtTwoSpec.carryRemainder

abbrev carryIncrement := RtTwoSpec.carryIncrement

end YeChenII

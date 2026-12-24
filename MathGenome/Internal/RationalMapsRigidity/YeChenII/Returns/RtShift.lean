import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtShift
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Fields
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Limitdefs
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtRadiusDef

noncomputable section

namespace YeChenII

@[inherit_doc RtShiftSpec.smallReturnAffineChart]
abbrev smallReturnAffineChart := RtShiftSpec.smallReturnAffineChart

@[inherit_doc RtShiftSpec.smallReturnAffineDomain]
abbrev smallReturnAffineDomain := @RtShiftSpec.smallReturnAffineDomain

@[inherit_doc RtShiftSpec.smallReturnAffineConjugate]
abbrev smallReturnAffineConjugate := @RtShiftSpec.smallReturnAffineConjugate

@[inherit_doc RtShiftSpec.SmallReturnShift]
abbrev SmallReturnShift := @RtShiftSpec.SmallReturnShift

@[inherit_doc RtShiftSpec.SmallReturnHypotheses]
abbrev SmallReturnHypotheses := @RtShiftSpec.SmallReturnHypotheses

@[inherit_doc RtShiftSpec.SmallReturnSeparation]
abbrev SmallReturnSeparation := @RtShiftSpec.SmallReturnSeparation

@[inherit_doc RtShiftSpec.largestDiskReturn]
abbrev largestDiskReturn := @RtShiftSpec.largestDiskReturn

end YeChenII

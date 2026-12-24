import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiRadialData
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiRescaled

noncomputable section

namespace YeChenII

@[inherit_doc HiRadialDataSpec.RadialData]
abbrev RadialData := @HiRadialDataSpec.RadialData

@[inherit_doc HiRadialDataSpec.RadialData.sourcePoint]
abbrev RadialData.sourcePoint := @HiRadialDataSpec.RadialData.sourcePoint

@[inherit_doc HiRadialDataSpec.RadialData.targetMap]
abbrev RadialData.targetMap := @HiRadialDataSpec.RadialData.targetMap

@[inherit_doc HiRadialDataSpec.HasRadialShift]
abbrev HasRadialShift := @HiRadialDataSpec.HasRadialShift

@[inherit_doc HiRadialDataSpec.IsBadRadialDirection]
abbrev IsBadRadialDirection := @HiRadialDataSpec.IsBadRadialDirection

end YeChenII

import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiRescaled
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiTargetDefs
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Fields
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Kerneldefs

noncomputable section

namespace YeChenII

@[inherit_doc HiRescaledSpec.RescaledTerminal]
abbrev RescaledTerminal := @HiRescaledSpec.RescaledTerminal

abbrev RescaledTerminal.positiveScale := @HiRescaledSpec.RescaledTerminal.positiveScale

abbrev RescaledTerminal.smallerScale := @HiRescaledSpec.RescaledTerminal.smallerScale

@[inherit_doc HiRescaledSpec.RescaledHistory]
abbrev RescaledHistory := @HiRescaledSpec.RescaledHistory

@[inherit_doc HiRescaledSpec.RescaledHistory.sourceScale]
abbrev RescaledHistory.sourceScale := @HiRescaledSpec.RescaledHistory.sourceScale

@[inherit_doc HiRescaledSpec.RescaledHistory.sourceChart]
abbrev RescaledHistory.sourceChart := @HiRescaledSpec.RescaledHistory.sourceChart

@[inherit_doc HiRescaledSpec.RescaledHistory.referenceChart]
abbrev RescaledHistory.referenceChart := @HiRescaledSpec.RescaledHistory.referenceChart

@[inherit_doc HiRescaledSpec.RescaledHistory.terminalChart]
abbrev RescaledHistory.terminalChart := @HiRescaledSpec.RescaledHistory.terminalChart

@[inherit_doc HiRescaledSpec.RescaledHistory.startTime]
abbrev RescaledHistory.startTime := @HiRescaledSpec.RescaledHistory.startTime

@[inherit_doc HiRescaledSpec.RescaledHistory.kernel]
abbrev RescaledHistory.kernel := @HiRescaledSpec.RescaledHistory.kernel

@[inherit_doc HiRescaledSpec.RescaledHistory.physicalPrefix]
abbrev RescaledHistory.physicalPrefix := @HiRescaledSpec.RescaledHistory.physicalPrefix

@[inherit_doc HiRescaledSpec.RescaledHistory.prefixDomain]
abbrev RescaledHistory.prefixDomain := @HiRescaledSpec.RescaledHistory.prefixDomain

@[inherit_doc HiRescaledSpec.RescaledHistory.prefix]
abbrev RescaledHistory.prefix := @HiRescaledSpec.RescaledHistory.prefix

@[inherit_doc HiRescaledSpec.RescaledHistory.positiveComponent]
abbrev RescaledHistory.positiveComponent := @HiRescaledSpec.RescaledHistory.positiveComponent

@[inherit_doc HiRescaledSpec.RescaledLagSequence]
abbrev RescaledLagSequence := @HiRescaledSpec.RescaledLagSequence

abbrev RescaledLagSequence.setoid := @HiRescaledSpec.RescaledLagSequence.setoid

@[inherit_doc HiRescaledSpec.RescaledLag]
abbrev RescaledLag := @HiRescaledSpec.RescaledLag

@[inherit_doc HiRescaledSpec.RescaledLag.zero]
abbrev RescaledLag.zero := @HiRescaledSpec.RescaledLag.zero

@[inherit_doc HiRescaledSpec.IsPositiveRescaledLag]
abbrev IsPositiveRescaledLag := @HiRescaledSpec.IsPositiveRescaledLag

@[inherit_doc HiRescaledSpec.HasRescaledPrefixLimitOn]
abbrev HasRescaledPrefixLimitOn := @HiRescaledSpec.HasRescaledPrefixLimitOn

@[inherit_doc HiRescaledSpec.HasRescaledPrefixLimit]
abbrev HasRescaledPrefixLimit := @HiRescaledSpec.HasRescaledPrefixLimit

@[inherit_doc HiRescaledSpec.HasRescaledKernel]
abbrev HasRescaledKernel := @HiRescaledSpec.HasRescaledKernel

@[inherit_doc HiRescaledSpec.HasRescaledPastClearance]
abbrev HasRescaledPastClearance := @HiRescaledSpec.HasRescaledPastClearance

@[inherit_doc HiRescaledSpec.HasRescaledHistory]
abbrev HasRescaledHistory := @HiRescaledSpec.HasRescaledHistory

@[inherit_doc HiRescaledSpec.IsPositiveRescaledHistory]
abbrev IsPositiveRescaledHistory := @HiRescaledSpec.IsPositiveRescaledHistory

@[inherit_doc HiRescaledSpec.IsSmallerRescaledHistory]
abbrev IsSmallerRescaledHistory := @HiRescaledSpec.IsSmallerRescaledHistory

@[inherit_doc HiRescaledSpec.IsRescaledLocalRelation]
abbrev IsRescaledLocalRelation := @HiRescaledSpec.IsRescaledLocalRelation

@[inherit_doc HiRescaledSpec.HasRescaledRelationGap]
abbrev HasRescaledRelationGap := @HiRescaledSpec.HasRescaledRelationGap

end YeChenII

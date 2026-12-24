import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiTargetDefs
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiLevelSequence

noncomputable section

namespace YeChenII

@[inherit_doc HiTargetDefsSpec.IsTransferTarget]
abbrev IsTransferTarget := @HiTargetDefsSpec.IsTransferTarget

@[inherit_doc HiTargetDefsSpec.HasTransferTarget]
abbrev HasTransferTarget := @HiTargetDefsSpec.HasTransferTarget

@[inherit_doc HiTargetDefsSpec.EarlyCriticalDiskExclusion]
abbrev EarlyCriticalDiskExclusion := @HiTargetDefsSpec.EarlyCriticalDiskExclusion

@[inherit_doc HiTargetDefsSpec.HasEarlyCriticalDiskExclusion]
abbrev HasEarlyCriticalDiskExclusion := @HiTargetDefsSpec.HasEarlyCriticalDiskExclusion

@[inherit_doc HiTargetDefsSpec.EarlyCriticalPointAvoidance]
abbrev EarlyCriticalPointAvoidance := @HiTargetDefsSpec.EarlyCriticalPointAvoidance

@[inherit_doc HiTargetDefsSpec.HasEarlyCriticalPointAvoidance]
abbrev HasEarlyCriticalPointAvoidance := @HiTargetDefsSpec.HasEarlyCriticalPointAvoidance

end YeChenII

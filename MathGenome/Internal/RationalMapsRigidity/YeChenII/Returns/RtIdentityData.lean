import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtIdentityData
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.GoodCenters
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Limitdefs

noncomputable section

namespace YeChenII

@[inherit_doc RtIdentityDataSpec.identityReturnMap]
abbrev identityReturnMap : RtIdentityDataSpec.identityReturnMap_type :=
  @RtIdentityDataSpec.identityReturnMap

@[inherit_doc RtIdentityDataSpec.identityReturnDomain]
abbrev identityReturnDomain : RtIdentityDataSpec.identityReturnDomain_type :=
  @RtIdentityDataSpec.identityReturnDomain

@[inherit_doc RtIdentityDataSpec.LocalIdentityReturn]
abbrev LocalIdentityReturn : RtIdentityDataSpec.LocalIdentityReturn_type :=
  @RtIdentityDataSpec.LocalIdentityReturn

@[inherit_doc RtIdentityDataSpec.IsIdentityReturnDisk]
abbrev IsIdentityReturnDisk : RtIdentityDataSpec.IsIdentityReturnDisk_type :=
  RtIdentityDataSpec.IsIdentityReturnDisk

@[inherit_doc RtIdentityDataSpec.IsIdentityReturnCenter]
abbrev IsIdentityReturnCenter : RtIdentityDataSpec.IsIdentityReturnCenter_type :=
  @RtIdentityDataSpec.IsIdentityReturnCenter

@[inherit_doc RtIdentityDataSpec.identityReturnTimes]
abbrev identityReturnTimes : RtIdentityDataSpec.identityReturnTimes_type :=
  @RtIdentityDataSpec.identityReturnTimes

@[inherit_doc RtIdentityDataSpec.identityReturnDisplacement]
abbrev identityReturnDisplacement : RtIdentityDataSpec.identityReturnDisplacement_type :=
  @RtIdentityDataSpec.identityReturnDisplacement

@[inherit_doc RtIdentityDataSpec.IsMinimizingIdentityReturn]
abbrev IsMinimizingIdentityReturn : RtIdentityDataSpec.IsMinimizingIdentityReturn_type :=
  @RtIdentityDataSpec.IsMinimizingIdentityReturn

@[inherit_doc RtIdentityDataSpec.identityReturnEpsilon]
abbrev identityReturnEpsilon : RtIdentityDataSpec.identityReturnEpsilon_type :=
  @RtIdentityDataSpec.identityReturnEpsilon

@[inherit_doc RtIdentityDataSpec.identityReturnScale]
abbrev identityReturnScale : RtIdentityDataSpec.identityReturnScale_type :=
  @RtIdentityDataSpec.identityReturnScale

end YeChenII

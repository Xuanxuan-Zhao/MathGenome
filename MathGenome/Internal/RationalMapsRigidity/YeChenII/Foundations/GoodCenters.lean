import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.GoodCenters
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Fields

namespace YeChenII

@[inherit_doc GoodCentersSpec.IsGoodCenter]
abbrev IsGoodCenter : GoodCentersSpec.IsGoodCenter_type := @GoodCentersSpec.IsGoodCenter

@[inherit_doc GoodCentersSpec.HasSmallExceptionalDensity]
abbrev HasSmallExceptionalDensity : GoodCentersSpec.HasSmallExceptionalDensity_type :=
  GoodCentersSpec.HasSmallExceptionalDensity

end YeChenII

import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRegular
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Field

noncomputable section

namespace YeChenExp

/-- The coefficient at scale `r n`, evaluated in rescaled coordinates. -/
abbrev rescaledCoefficient := Specs.YeChenExp.MRegular.rescaledCoefficient

/-- A univalent chart in which the local limit has constant unit coefficient. -/
abbrev IsRegularFieldChart := Specs.YeChenExp.MRegular.IsRegularFieldChart

/-- Points with a neighborhood admitting local convergence in a univalent chart. -/
abbrev regularLocus := Specs.YeChenExp.MRegular.regularLocus

/-- The local limiting coefficient on the regular locus, extended by zero. -/
abbrev regularField := Specs.YeChenExp.MRegular.regularField

end YeChenExp

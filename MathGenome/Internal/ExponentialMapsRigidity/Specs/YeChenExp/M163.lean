import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MImages
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Geometry

open Set

namespace Specs.YeChenExp.M163

/-- Lemma 16.3. The terminal map on the source disk is a holomorphic
universal covering of the complementary component containing its center value. -/
def source_terminal_universal_cover_type : Prop :=
  ∀ c μ Γ U r m H G₀,
    MImages.IsSourceDiskHistory c μ Γ U r m H →
    MImages.SourceCapHypotheses c Γ U r m H G₀ →
    Geometry.PlaneHolomorphicCover Base.unitDisk
      (connectedComponentIn (MSingularSet.closedSingularSet c U r)ᶜ (G₀ 0)) G₀ ∧
    IsSimplyConnected Base.unitDisk

end Specs.YeChenExp.M163

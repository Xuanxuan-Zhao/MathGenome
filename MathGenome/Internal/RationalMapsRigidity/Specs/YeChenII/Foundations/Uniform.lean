import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.LoopSeparation
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Coverdefs

namespace YeChenII.UniformSpec

open DiskSpec CoverdefsSpec LoopSeparationSpec

/-- Every point of a domain omitting three sphere points can be the basepoint
of an unbranched holomorphic universal cover by the disk. -/
def exists_pointed_disk_cover_type : Prop :=
  ∀ U : Set S, IsOpen U → IsConnected U → OmitsThree U →
    ∀ x ∈ U, ∃ p : ℂ → S, IsPointedDiskCover U x p

/-- An open set with three omitted sphere points has pointed disk covers on
each connected component. -/
def isHyperbolic_of_omitsThree_type : Prop :=
  ∀ U : Set S, IsOpen U → OmitsThree U → IsHyperbolic U

end YeChenII.UniformSpec

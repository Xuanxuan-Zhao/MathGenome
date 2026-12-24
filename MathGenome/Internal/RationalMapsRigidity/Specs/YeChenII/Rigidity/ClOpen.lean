import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClHyper

namespace YeChenII.ClOpenSpec

open RatdefsSpec (Rat ratTopology)
open ClHyperSpec (Hyperbolic)

/-- Hyperbolicity is open in the full degree-`d` space with the uniform spherical
topology. -/
def hyperbolic_isOpen_type : Prop :=
  ∀ d : ℕ, 2 ≤ d → @IsOpen (Rat d) (ratTopology d) {f | Hyperbolic f}

end YeChenII.ClOpenSpec

import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClBall

noncomputable section
namespace YeChenII.MaxballSpec

open ClBallSpec (ParameterBall)
open ClHyperSpec (Hyperbolic)
open RatdefsSpec (Rat ratTopology)

local instance (d : ℕ) : TopologicalSpace (Rat d) := ratTopology d

/-- Every nonempty open set without hyperbolic maps contains a coefficient ball
with holomorphic labels for all simple critical points and all attracting cycles.
The same proper subset of critical labels is attracted throughout the ball,
with the assignment of those labels to their cycles also fixed. -/
def exists_parameterBall_type : Prop :=
  ∀ {d : ℕ} (_hd : 2 ≤ d) (U : Set (Rat d)), IsOpen U → U.Nonempty →
    (∀ f ∈ U, ¬ Hyperbolic f) →
    ∃ B : ParameterBall d, ∀ t : B.ball, B.rat t ∈ U

end YeChenII.MaxballSpec

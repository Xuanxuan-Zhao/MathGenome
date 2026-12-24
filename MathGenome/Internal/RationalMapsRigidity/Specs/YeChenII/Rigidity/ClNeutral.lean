import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClBall
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClDivisor

noncomputable section

namespace YeChenII.ClNeutralSpec

/-- Every positive return at a fixed point over the parameter ball has
multiplier off the unit circle. -/
def parameterBall_noNeutral_type : Prop :=
  ∀ {d : ℕ} (B : ClBallSpec.ParameterBall d) (t : B.ball)
    (m : ℕ), 1 ≤ m → ∀ z : DiskSpec.S,
    RatdefsSpec.ratIterate (B.rat t) m z = z →
    ‖ClDivisorSpec.fixedPointMultiplier (RatdefsSpec.ratIterate (B.rat t) m) z‖ ≠ 1

end YeChenII.ClNeutralSpec

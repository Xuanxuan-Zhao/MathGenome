import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClBall

namespace YeChenII.ParamAttractSpec

open DiskSpec DynSpec CyclesSpec ClBallSpec

/-- Proposition 18.9. Every Fatou point of every map on the full parameter
ball tends to an attracting cycle. -/
def parameterBall_fatou_tends_to_attracting_type : Prop :=
  ∀ {d : ℕ} (B : ParameterBall d) (t : B.ball) (x : S),
    x ∈ fatouSet (B.rat t) →
    ∃ C : Cycle (B.rat t), IsAttractingCycle C ∧ TendsToCycle x C

end YeChenII.ParamAttractSpec

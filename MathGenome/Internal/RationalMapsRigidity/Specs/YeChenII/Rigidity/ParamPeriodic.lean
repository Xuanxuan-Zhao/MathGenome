import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClBall
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClRotation

namespace YeChenII.ParamPeriodicSpec

open Set DiskSpec RatdefsSpec DynSpec CyclesSpec ClBallSpec ClRotationSpec

/-- The classification of periodic Fatou components on the parameter ball.
In the attracting case the cycle of components has the same period as the
attracting orbit and each component contains exactly its corresponding phase. -/
def parameterBall_periodicFatou_type : Prop :=
  ∀ {d : ℕ} (B : ParameterBall d) (t : B.ball) (U : Set S) (m : ℕ),
    let f := B.rat t
    HasExactFatouPeriod f U m →
      (∃ (a : S) (C : Cycle f),
        HasExactPeriod f a m ∧ C.val = forwardOrbit f a ∧ a ∈ U ∧
        ∀ j < m, let Uj := ratIterate f j '' U
          Uj ∈ immediateBasinComponents C ∧ Uj ∩ C.val = {ratIterate f j a}) ∨
      IsRotationAnnulus f U m

end YeChenII.ParamPeriodicSpec

import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClBall
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClHyper
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClParamdefs

noncomputable section

namespace YeChenII

@[inherit_doc ClBallSpec.ParameterBall]
abbrev ParameterBall : ClBallSpec.ParameterBall_type := ClBallSpec.ParameterBall

namespace ParameterBall

@[inherit_doc ClBallSpec.ParameterBall.ball]
abbrev ball {d : ℕ} (B : ParameterBall d) : Set (ParameterSpace (2 * d + 1)) :=
  ClBallSpec.ParameterBall.ball B

@[inherit_doc ClBallSpec.ParameterBall.rat]
abbrev rat {d : ℕ} (B : ParameterBall d) (t : B.ball) : Rat d :=
  ClBallSpec.ParameterBall.rat B t

end ParameterBall

end YeChenII

import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClBall
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClWandertail

namespace YeChenII.ParamWanderingSpec

open ClBallSpec ClWandertailSpec DiskSpec DynSpec
open Function Set

/-- Every Fatou component of every map on the parameter ball has a repeated
forward component. -/
def param_wandering_type : Prop :=
  ∀ {d : ℕ} (B : ParameterBall d) (t : B.ball) (x : S),
    x ∈ fatouSet (B.rat t) →
    ¬ Pairwise (Disjoint on orbitComponent (B.rat t) x)

end YeChenII.ParamWanderingSpec

import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Exp

namespace Specs.YeChenExp.OpenDenseHyperbolic

/-- The hyperbolic parameters form an open dense subset of the punctured plane. -/
def isOpen_dense_hyperbolic_type : Prop :=
  IsOpen {c : Exp.Parameter | Exp.Hyperbolic c} ∧
    Dense {c : Exp.Parameter | Exp.Hyperbolic c}

end Specs.YeChenExp.OpenDenseHyperbolic

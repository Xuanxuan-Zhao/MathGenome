import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Exp

namespace Specs.YeChenExp.DenseHyperbolic

/-- Parameters with an attracting periodic orbit are dense in the punctured plane. -/
def dense_hyperbolic_type : Prop :=
  Dense {c : Exp.Parameter | Exp.Hyperbolic c}

end Specs.YeChenExp.DenseHyperbolic

import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.DenseHyperbolic
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.OpenDenseHyperbolic
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.OpenHyperbolic

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.DenseHyperbolic
namespace YeChenExp

/-- Persistence and density give the open dense hyperbolic locus. -/
theorem isOpen_dense_hyperbolic_conditional
    (hdense : Specs.YeChenExp.DenseHyperbolic.dense_hyperbolic_type) :
    Specs.YeChenExp.OpenDenseHyperbolic.isOpen_dense_hyperbolic_type :=
  ⟨isOpen_hyperbolic, hdense⟩

end YeChenExp

theorem _root_.«YeChenExp».«isOpen_dense_hyperbolic» : _root_.«Specs».«YeChenExp».«OpenDenseHyperbolic».«isOpen_dense_hyperbolic_type» :=
  @_root_.«YeChenExp».«isOpen_dense_hyperbolic_conditional» (@_root_.«YeChenExp».«dense_hyperbolic»)

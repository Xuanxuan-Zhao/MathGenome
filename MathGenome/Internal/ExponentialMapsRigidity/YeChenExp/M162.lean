import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M162EscapingAdditive

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M162ContinuationReduction
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M162EscapingAdditive
namespace YeChenExp

open Specs.YeChenExp

/-- Assemble Corollary 16.2 by applying the reduction to the escaping additive case. -/
theorem continuation_on_hyperbolic_balls_conditional
    (reduction : M162ContinuationReduction.continuation_from_escaping_additive_tail_type)
    (escapingAdditive : M162EscapingAdditive.continuation_escaping_additive_tail_type) :
    M162.continuation_on_hyperbolic_balls_type :=
  reduction escapingAdditive

end YeChenExp

theorem _root_.«YeChenExp».«continuation_on_hyperbolic_balls» : _root_.«Specs».«YeChenExp».«M162».«continuation_on_hyperbolic_balls_type» :=
  @_root_.«YeChenExp».«continuation_on_hyperbolic_balls_conditional» (@_root_.«YeChenExp».«continuation_from_escaping_additive_tail») (@_root_.«YeChenExp».«continuation_escaping_additive_tail»)

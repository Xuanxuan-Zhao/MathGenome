import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Base
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Exp

open Filter Function

namespace Specs.YeChenExp.NullEscape

/-- The escaping set of each nonzero exponential parameter has zero planar area. -/
def null_escape_type : Prop :=
  ∀ (c : ℂ), c ≠ 0 →
    Base.planeArea {x : ℂ | Tendsto (fun n : ℕ => ‖(Exp.f c)^[n] x‖) atTop atTop} = 0

end Specs.YeChenExp.NullEscape

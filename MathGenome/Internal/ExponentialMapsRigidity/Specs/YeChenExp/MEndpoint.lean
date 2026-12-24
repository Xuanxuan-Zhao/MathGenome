import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MInverseRadius
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.LiminfLimsup

open Filter Function

namespace Specs.YeChenExp.MEndpoint

abbrev endpointLimitSet_type := ℂ → ℝ → Set ℂ

/-- The set `L_c` of (7.4) for the map with parameter `λ` and threshold `0 < c < 1/4`.
The minimum includes the starting point and the endpoint, and each segment has
its own starting point. -/
def endpointLimitSet : endpointLimitSet_type := fun lam c =>
  {w | ∃ (z : ℕ → ℂ) (n : ℕ → ℕ),
    Tendsto n atTop atTop ∧
    c ≤ liminf (fun k => (Finset.Iic (n k)).inf'
      Finset.nonempty_Iic (fun j => ‖(Exp.f lam)^[j] (z k)‖)) atTop ∧
    Tendsto (fun k => MInverseRadius.truncatedInverseRadius lam (n k) (z k))
      atTop (nhds 0) ∧
    Tendsto (fun k => (Exp.f lam)^[n k] (z k)) atTop (nhds w)}

end Specs.YeChenExp.MEndpoint

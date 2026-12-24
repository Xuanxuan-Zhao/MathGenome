import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MInverseRadius
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.LiminfLimsup

open Filter Function

namespace YeChenExp

/-- The limits of endpoints of increasingly long orbit segments whose minimum
moduli have lower limit at least `c` and whose truncated inverse radii tend to zero.
In (7.4), the parameter `lam` is nonzero and `0 < c < 1/4`. -/
def endpointLimitSet (lam : ℂ) (c : ℝ) : Set ℂ :=
  {w | ∃ (z : ℕ → ℂ) (n : ℕ → ℕ),
    Tendsto n atTop atTop ∧
    c ≤ liminf (fun k => (Finset.Iic (n k)).inf'
      Finset.nonempty_Iic (fun j => ‖(f lam)^[j] (z k)‖)) atTop ∧
    Tendsto (fun k => truncatedInverseRadius lam (n k) (z k)) atTop (nhds 0) ∧
    Tendsto (fun k => (f lam)^[n k] (z k)) atTop (nhds w)}

end YeChenExp

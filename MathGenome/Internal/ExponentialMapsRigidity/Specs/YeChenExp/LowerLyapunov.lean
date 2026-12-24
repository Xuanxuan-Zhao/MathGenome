import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Instances.EReal.Lemmas

open Filter
open scoped ENNReal

namespace Specs.YeChenExp.LowerLyapunov

/-- Polynomial lower bounds on the closest returns give a nonnegative
lower Euclidean Lyapunov exponent at the omitted value. -/
def lower_lyapunov_type : Prop :=
  ∀ {c : Exp.Parameter}, ¬ Exp.Hyperbolic c →
    ∀ {A β : ℝ}, 0 < A → 0 < β →
      (∀ n : ℕ, 1 ≤ n → ENNReal.ofReal (A * (n : ℝ) ^ (-β)) ≤ Exp.b c n) →
      0 ≤ liminf (fun n : ℕ => (↑(Real.log ‖Exp.D c n‖ / (n : ℝ)) : EReal)) atTop

end Specs.YeChenExp.LowerLyapunov

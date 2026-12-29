import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.UniformSpace.UniformConvergence

namespace Specs.JointExpansions.AN13

def absolutePolynomialApproximation : Prop :=
  ∀ M : ℝ, 0 ≤ M → ∃ p : ℕ → Polynomial ℝ,
    TendstoUniformlyOn (fun n t => (p n).eval t) (fun t => |t|)
      Filter.atTop (Set.Icc (-M) M)

end Specs.JointExpansions.AN13

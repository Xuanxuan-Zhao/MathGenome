import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Standing
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

open Filter
open scoped BigOperators Topology

namespace Specs.YeChenExp.FieldConsequences

/-- An invariant Julia line field forces controlled returns of the omitted value
and divergence of the reciprocal-derivative sums starting at time zero. -/
def field_consequences_type : Prop :=
  ∀ (c : ℂ), c ≠ 0 → ∀ (μ : ℂ → ℂ),
    Field.InvariantLineFieldOn (Exp.f c) (Julia.J c) μ →
    (∃ L C : ℝ, 0 < L ∧ 0 < C ∧
      ∃ d : ℕ → ℕ, StrictMono d ∧ (∀ n, 0 < d n) ∧
        Tendsto (fun n => Exp.a c (d n)) atTop (𝓝 0) ∧
        (∀ n, L ≤ ‖Exp.D c (d n)‖ ∧ ‖Exp.D c (d n)‖ ≤ C)) ∧
    Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n, ‖Exp.D c j‖⁻¹) atTop atTop

end Specs.YeChenExp.FieldConsequences

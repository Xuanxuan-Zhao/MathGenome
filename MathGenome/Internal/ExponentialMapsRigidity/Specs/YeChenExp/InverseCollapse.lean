import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Field
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Julia
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MInverseRadius

open Filter Function
open scoped Topology

namespace Specs.YeChenExp.InverseCollapse

/-- At a Lebesgue point carrying an invariant Julia line field, the marked
inverse radii, including their truncations at one, vanish along every
sequence of times tending to infinity with bounded forward images. -/
def inverse_radius_tendsto_zero_type : Prop :=
  ∀ (c : ℂ), c ≠ 0 → ∀ (μ : ℂ → ℂ),
    Field.InvariantLineFieldOn (Exp.f c) (Julia.J c) μ →
    ∀ (x : ℂ), Field.IsLebesguePoint μ x → ‖μ x‖ = 1 →
    ∀ n : ℕ → ℕ, Tendsto n atTop atTop →
      Bornology.IsBounded (Set.range fun j => (Exp.f c)^[n j] x) →
      Tendsto (fun j => MInverseRadius.inverseRadius c (n j) x) atTop (𝓝 0) ∧
      Tendsto (fun j => MInverseRadius.truncatedInverseRadius c (n j) x) atTop (𝓝 0)

end Specs.YeChenExp.InverseCollapse

import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LRotationEntry

open Filter Set
open scoped Topology

namespace Specs.YeChenExp.L202

open Limits LReturns LRotationEntry

/-- Proposition 20.2. A near-record arrival in the return component
from bounded, uniformly controlled Lebesgue points excludes a common
rotation chart for the return group. -/
def exclusion_of_rotations_type : Prop :=
  ∀ {c μ U r d a x w} {k : ℕ → ℕ}, LComponentData.LComponentData c μ U r d a →
    let A := returnComponent c U r d a
    (∃ E : Set ℂ, Bornology.IsBounded E ∧ (∀ n, x n ∈ E) ∧
      (∀ p ∈ E, Field.IsLebesguePoint μ p ∧ ‖μ p‖ = 1) ∧
      ∀ ε > 0, ∃ δ > 0, ∀ p ∈ E, ∀ t : ℝ, 0 < t → t < δ →
        Field.meanNormError μ p t < ε) →
    w ∈ A → Tendsto (fun n => normalizedOrbit c r x n (k n)) (freeFilter U) (𝓝 w) →
    (∀ ε > 0, ∀ᶠ n in freeFilter U, ∀ j ≤ k n, ‖w‖ - ε ≤ ‖normalizedOrbit c r x n j‖) →
    ¬ ∃ P Q, RotationChart c U r A P Q

end Specs.YeChenExp.L202

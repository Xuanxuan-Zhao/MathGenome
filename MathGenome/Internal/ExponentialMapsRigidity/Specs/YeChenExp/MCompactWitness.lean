import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MCompactSetup
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MEndpoint

open Filter Function MeasureTheory Set
open scoped Topology

namespace Specs.YeChenExp.MCompactWitness

/-- Failure of almost-everywhere accumulation at zero yields the compact
endpoint set carrying positive field area, with a marked point as in §12.4. -/
def exists_compact_field_witness_type : Prop :=
  ∀ (lam : ℂ) (μ : ℂ → ℂ), Standing.Standing_value lam μ →
    (¬ ∀ᵐ x ∂Base.planeArea, ‖μ x‖ = 1 →
      MapClusterPt (0 : ℂ) atTop (fun j : ℕ => (Exp.f lam)^[j] x)) →
    ∃ c : ℝ, 0 < c ∧ c < 1 / 4 ∧
      ∃ d : MCompactSetup.CompactData lam μ,
        d.K = MEndpoint.endpointLimitSet lam (c / 2) ∧
        0 < Base.planeArea (d.K ∩ {z | ‖μ z‖ = 1})

end Specs.YeChenExp.MCompactWitness

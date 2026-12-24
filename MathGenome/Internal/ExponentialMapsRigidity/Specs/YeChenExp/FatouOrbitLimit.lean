import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.ParameterModels
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Julia
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

open Set Filter D12Complex

namespace Specs.YeChenExp.FatouOrbitLimit

/-- Near a parameter in the closure of the attracting locus, a neighborhood on
which zero is in the Fatou set admits a finite holomorphic subsequential limit
of the positive iterates of zero, in the ordinary complex metric. -/
def fatou_zero_orbit_limit_type : Prop :=
  ∀ (c₀ : ℂ), c₀ ∈ closure {c : ℂ | ParameterModels.additiveHyperbolic c} →
    ∀ (U : Set ℂ), IsOpen U → c₀ ∈ U →
      (∀ c ∈ U, 0 ∈ Julia.Fatou (Complex.exp c)) →
      ∃ (r : ℝ) (n : ℕ → ℕ) (g : ℂ → ℂ),
        0 < r ∧ Metric.ball c₀ r ⊆ U ∧ StrictMono n ∧ (∀ j, 0 < n j) ∧
          HolomorphicOn (Metric.ball c₀ r) g ∧
          TendstoLocallyUniformlyOn (fun j c => Exp.a (Complex.exp c) (n j))
            g atTop (Metric.ball c₀ r)

end Specs.YeChenExp.FatouOrbitLimit

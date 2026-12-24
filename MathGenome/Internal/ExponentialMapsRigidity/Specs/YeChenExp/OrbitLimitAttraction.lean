import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.ParameterModels
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

open Filter Metric Set
open scoped Topology

namespace Specs.YeChenExp.OrbitLimitAttraction

/-- A holomorphic subsequential limit of the omitted orbit on a disk with a dense
hyperbolic locus forces the entire disk to be hyperbolic. -/
def attraction_of_orbit_limit_type : Prop :=
  ∀ (c₀ : ℂ) (r : ℝ), 0 < r →
    ball c₀ r ⊆ closure (ball c₀ r ∩ {c | ParameterModels.additiveHyperbolic c}) →
    ∀ (n : ℕ → ℕ), StrictMono n → (∀ j, 0 < n j) →
    ∀ (g : ℂ → ℂ), DifferentiableOn ℂ g (ball c₀ r) →
    TendstoLocallyUniformlyOn (fun j c => Exp.a (Complex.exp c) (n j)) g atTop (ball c₀ r) →
    ball c₀ r ⊆ {c | ParameterModels.additiveHyperbolic c}

end Specs.YeChenExp.OrbitLimitAttraction

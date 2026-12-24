import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MEndpoint
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Julia
import Mathlib.Topology.MetricSpace.Bounded

open Set

namespace Specs.YeChenExp.MEndpointInjective

open Exp Julia MEndpoint

/-- The exponential map is injective on the set of endpoint limits of (7.4). -/
def endpointLimitSet_injOn_type : Prop :=
  ∀ (lam : ℂ) (c : ℝ), lam ≠ 0 → J lam = univ →
    (∀ p w, PeriodicPoint lam p w → Repelling lam p w) →
    0 < c → c < 1 / 4 → InjOn (f lam) (endpointLimitSet lam c)

/-- The exponential map is injective on a bounded open neighborhood of the
set of endpoint limits. -/
def endpointLimitSet_injective_neighborhood_type : Prop :=
  ∀ (lam : ℂ) (c : ℝ), lam ≠ 0 → J lam = univ →
    (∀ p w, PeriodicPoint lam p w → Repelling lam p w) →
    0 < c → c < 1 / 4 →
    ∃ U : Set ℂ, IsOpen U ∧ Bornology.IsBounded U ∧ endpointLimitSet lam c ⊆ U ∧
      InjOn (f lam) U

end Specs.YeChenExp.MEndpointInjective

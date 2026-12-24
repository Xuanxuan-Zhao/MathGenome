import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MEndpoint
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Julia

open Set

namespace Specs.YeChenExp.MEndpointCompact

open Exp Julia MEndpoint

/-- The set of endpoint limits of (7.4) is compact. -/
def endpointLimitSet_compact_type : Prop :=
  ∀ (lam : ℂ) (c : ℝ), lam ≠ 0 → J lam = univ →
    (∀ p w, PeriodicPoint lam p w → Repelling lam p w) →
    0 < c → c < 1 / 4 → IsCompact (endpointLimitSet lam c)

/-- The exponential map sends the set of endpoint limits onto itself. -/
def endpointLimitSet_image_eq_type : Prop :=
  ∀ (lam : ℂ) (c : ℝ), lam ≠ 0 → J lam = univ →
    (∀ p w, PeriodicPoint lam p w → Repelling lam p w) →
    0 < c → c < 1 / 4 →
    f lam '' endpointLimitSet lam c = endpointLimitSet lam c

end Specs.YeChenExp.MEndpointCompact

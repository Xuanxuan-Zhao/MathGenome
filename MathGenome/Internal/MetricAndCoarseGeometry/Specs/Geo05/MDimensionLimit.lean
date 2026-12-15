import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MDistortion

set_option autoImplicit false

open Filter
open scoped ENNReal Topology

namespace Specs.Geo05.MDimensionLimit

/-- Each fixed nonnegative radius eventually lies strictly below the cutoff
as the real dimension parameter tends to infinity. -/
def eventuallyBelowCutoffType : Prop :=
  ∀ K r : ℝ, 0 ≤ r →
    ∀ᶠ N : ℝ in atTop, ENNReal.ofReal r < MDistortion.DValue K N

/-- At each fixed radius, the distortion coefficient tends to the time
parameter as the real dimension parameter tends to infinity. -/
def tendstoTauType : Prop :=
  ∀ K t r : ℝ, 0 < t → t < 1 → 0 ≤ r →
    Tendsto (fun N : ℝ => MDistortion.tauValue K N t r) atTop (𝓝 (ENNReal.ofReal t))

end Specs.Geo05.MDimensionLimit

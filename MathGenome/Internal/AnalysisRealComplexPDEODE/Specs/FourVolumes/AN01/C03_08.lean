import Mathlib.Analysis.Complex.Basic

open Set Filter Topology

namespace Specs.FourVolumes.AN01

/-- Pulling back the real neighborhoods to the open interval approaches
the left endpoint from above and the right endpoint from below. -/
def uniformContinuousIooIffEndpointLimits : Prop :=
  ∀ {a b : ℝ} {𝕜 : Type} [RCLike 𝕜] {f : Ioo a b → 𝕜},
    a < b → Continuous f →
    (UniformContinuous f ↔
      (∃ L, Tendsto f (comap Subtype.val (𝓝 a)) (𝓝 L)) ∧
      (∃ R, Tendsto f (comap Subtype.val (𝓝 b)) (𝓝 R)))

end Specs.FourVolumes.AN01

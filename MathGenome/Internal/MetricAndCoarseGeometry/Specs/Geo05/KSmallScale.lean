import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KChord

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace Specs.Geo05.KSmallScale

/-- The normalized opposite length of a shrinking model hinge converges to the
Euclidean chord of its limiting angle. The two fixed radii are positive. -/
def tendstoOppositeLengthType : Prop :=
  ∀ {k r s θ : ℝ} {u : ℝ → ℝ}, 0 < r → 0 < s →
    (∀ᶠ h in 𝓝[>] (0 : ℝ), KModels.admissibleLengthsValue k (h * r) (h * s) (h * u h)) →
    Tendsto (fun h => KModels.comparisonAngleValue k (h * r) (h * s) (h * u h))
      (𝓝[>] (0 : ℝ)) (𝓝 θ) →
    Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 (KChord.chordValue r s θ))

end Specs.Geo05.KSmallScale

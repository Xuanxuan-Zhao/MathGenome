import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.WeakData
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

noncomputable section

open Filter Set
open scoped Topology

namespace Specs.YeChenExp.FirstVariation

open Base WeakData

/-- The first variation of the normalized Beltrami motion in common source
and target coordinates. Compact sets are eventually inside the chart domain. -/
def first_variation_type : Prop :=
  ∀ ν : SphereBeltramiCoefficient, IsMeasurableBeltrami ν →
    (∃ k : ℝ, BeltramiBound ν k) →
    ∀ H : ℂ → Sphere ≃ₜ Sphere,
      (∀ᶠ t in 𝓝[≠] (0 : ℂ),
        IsNormalizedBeltramiSolution (fun z => t * ν z) (H t)) →
      ∃ V : SphereVectorField,
        ContinuousSphereVectorField V ∧ SobolevSphereVectorField V ∧
        VectorDbarEquation V ν ∧ NormalizedVectorField V ∧
        ∀ c : SphereChart,
          (∀ K : Set ℂ, IsCompact K →
            ∀ᶠ t in 𝓝[≠] (0 : ℂ), K ⊆ chartMapDomain (H t) c c) ∧
          TendstoLocallyUniformly
            (fun (t : ℂ) z => (chartMap (H t) c c z - z) / t)
            (vectorInChart c V) (𝓝[≠] (0 : ℂ))

end Specs.YeChenExp.FirstVariation

import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtSecants
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtMarked

open Filter Set MeasureTheory Metric
open scoped Topology

namespace YeChenII.RtEarlierSpec

open DiskSpec CoefficientSpec FieldsSpec RtIdentityDataSpec

/-- At a good marked center, no strict positive prefix of the minimizing
return can land at a displacement bounded in units of its shrinking scale.
The formulation uses equality in the physical chart, including for returns
whose chart domain has yet to be established. -/
def noEarlierIdentityReturn_type : Prop :=
  ∀ (s : RtSecantsSpec.Data) (μ : SphereCoefficient univ)
    (ω : ℂ → ℂ) (tol : ℕ → ℝ) (zlim : ℂ),
    s.l.NeBot → s.l ≤ atTop → s.Valid →
    NormalizedJuliaField s.degree_ge s.f μ →
    zlim ∈ disk s.center s.radius →
    ContinuousOn ω (disk s.center s.radius) →
    (∀ z ∈ disk s.center s.radius, ‖ω z‖ = 1) →
    Tendsto s.z₀ s.l (𝓝 zlim) → Tendsto tol s.l (𝓝 0) →
    (∀ᶠ n in s.l,
      IsIdentityReturnCenter s.f μ (s.Y n) ω (tol n) s.center s.radius (s.z₀ n) ∧
      IntegrableOn (planeSphereBeltramiPull (s.Y n) μ) (disk s.center s.radius) planeArea) →
    ∀ A > (0 : ℝ), ∀ᶠ n in s.l, ∀ k w, 0 < k → k < s.p n →
      ‖w‖ ≤ A * s.rho n →
      RatdefsSpec.ratIterate s.f k (s.Y n (s.z₀ n)) ≠ s.Y n (s.z₀ n + w)

end YeChenII.RtEarlierSpec

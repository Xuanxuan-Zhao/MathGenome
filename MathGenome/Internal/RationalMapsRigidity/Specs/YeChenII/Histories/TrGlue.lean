import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.Angular

open Filter
open scoped Topology
open D12Complex (SphereCoordinate)

namespace YeChenII.TrGlueSpec

open DiskSpec CoefficientSpec AngularSpec

/-- Regular limits on a common disk at every scale in a shrinking interval
force a constant limit on the plane at scales little-o of the upper endpoint.
The filter can in particular be the common free ultrafilter of the data. -/
def trGlue_type : Prop :=
  ∀ {ι : Type*} (l : Filter ι) [l.NeBot] (c : SphereCoordinate) (u : UnitPhase)
    (p : S) (μ : SphereCoefficient Set.univ) (θ : ℝ) (lower upper : ι → ℝ),
    (∀ᶠ i in l, 0 < lower i ∧ lower i ≤ upper i) →
    Tendsto upper l (𝓝 0) →
    (∀ t : ι → ℝ, (∀ᶠ i in l, lower i ≤ t i ∧ t i ≤ upper i) →
      NormalizedRegularLimit l c u p t μ θ) →
    ∀ s : ι → ℝ, (∀ᶠ i in l, lower i ≤ s i ∧ s i ≤ upper i) →
      Tendsto (fun i => s i / upper i) l (𝓝 0) →
      ∃ ω : UnitPhase,
        CoefficientTendstoLocallyL1 l (fun _ => Set.univ)
          (fun i => planeSphereBeltramiPull (A c u p (s i)) μ) Set.univ
          (fun _ => (ω : ℂ))

end YeChenII.TrGlueSpec

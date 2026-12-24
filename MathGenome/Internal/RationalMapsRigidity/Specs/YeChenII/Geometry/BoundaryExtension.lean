import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.EnergyDefs
import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch14.SubharmonicDefinition

open Set Filter
open scoped Topology
open D12Complex (SphereCoordinate sphereCoordinate SubharmonicOn)

namespace YeChenII.BoundaryExtensionSpec

open DiskSpec (S PlaneSphereHolomorphicOn)
open EnergySpec (HasBoundaryVanishingGreen)
open GreenSpec (HasSphereGreen sphereChartRegion sphereGreen)

/-- Interior limits at the boundary of the pole component suffice for
continuity of the zero extension away from the pole. -/
def hasBoundaryVanishingGreen_of_tendsto_zero_type : Prop :=
  ∀ (U : Set S) (p : S), HasSphereGreen U p →
    (∀ q ∈ frontier (connectedComponentIn U p),
      Tendsto (sphereGreen U p) (𝓝[connectedComponentIn U p] q) (𝓝 0)) →
    HasBoundaryVanishingGreen U p

/-- The real zero extension is continuous away from the pole and subharmonic
in the sphere coordinates on that punctured region. -/
def sphereGreen_boundaryExtension_type : Prop :=
  ∀ (U : Set S) (p : S), HasBoundaryVanishingGreen U p →
    ContinuousOn (sphereGreen U p) ({p}ᶜ) ∧
      ∀ c : SphereCoordinate,
        SubharmonicOn (sphereChartRegion c ({p}ᶜ)) (sphereGreen U p ∘ (sphereCoordinate c).symm)

/-- The same subharmonicity in any conformal coordinate, expressed more
generally by pullback along a holomorphic parametrization missing the pole. -/
def sphereGreen_subharmonic_pullback_type : Prop :=
  ∀ (U : Set S) (p : S), HasBoundaryVanishingGreen U p →
    ∀ (V : Set ℂ) (f : ℂ → S), PlaneSphereHolomorphicOn V f → MapsTo f V ({p}ᶜ) →
      SubharmonicOn V (sphereGreen U p ∘ f)

end YeChenII.BoundaryExtensionSpec

import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.FrameSecantField
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.KillingVelocities

open scoped Manifold ContDiff Topology
open Filter
open Specs.GeoEleven.FrameCharts Specs.GeoEleven.FrameInterpolation
open Specs.GeoEleven.KillingVelocities Specs.GeoEleven.IsometryFrames

namespace Specs.GeoEleven.FrameLimitDirections

/-- A normalized limit of isometry-orbit secants, transported back from the
frame chart, belongs to the subspace of lifted Killing velocities. -/
def limitDirection_memType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (g : _root_.GeoEleven.RiemannianMetricData (M := M) 𝓘(ℝ, E)),
    LengthDistance.completeDef g →
    ∀ {h : IsOpen (frameSet E M)} (u : frameOpen h)
      (S : KillingSubmodule g) (J : VelocityLinearMap u)
      (f : ℕ → isometryGroupValue g) (v : ℕ → frameOpen h) (w : E × (E →L[ℝ] E)),
      (∀ i, (v i).val = spatialJet (f i).val u.val) →
      Tendsto v atTop (𝓝 u) →
      let κ := extChartAt (frameModel E) u
      let d := fun i => κ (v i) - κ u
      let a := fun i => ‖d i‖
      (∀ i, 0 < a i) →
      Tendsto (fun i => (a i)⁻¹ • d i) atTop (𝓝 w) →
      mfderiv (𝓘(ℝ, E × (E →L[ℝ] E))) (frameModel E) κ.symm (κ u) w ∈ S.val.map J.val

end Specs.GeoEleven.FrameLimitDirections

import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.CoverDefinitions
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Topology.Connected.LocallyPathConnected

open scoped ContDiff Manifold

namespace GeoElevenSpecs.D02

/-- The projection of a connected based cover of a simply connected, locally
path connected space is a pointed homeomorphism. -/
def simplyConnectedCoverHomeomorphType : Prop :=
  ∀ {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]
    [ConnectedSpace E] [SimplyConnectedSpace B] [LocallyPathConnectedSpace B]
    {p : E → B} {e : E} {b : B}, BasedCover p e b →
      ∃ h : E ≃ₜ B, h e = b ∧ ∀ x, h x = p x

/-- For smooth manifolds, a connected based covering projection which is a
smooth local diffeomorphism over a simply connected base is a diffeomorphism. -/
def simplyConnectedCoverDiffeomorphType : Prop :=
  ∀ {E F M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace E M]
    [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [ChartedSpace F N]
    [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N]
    [ConnectedSpace M] [SimplyConnectedSpace N]
    {p : M → N} {e : M} {b : N}, BasedCover p e b →
      IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ p →
      ∃ h : Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) M N ∞, h e = b ∧ ∀ x, h x = p x

end GeoElevenSpecs.D02

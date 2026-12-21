import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.MarkedIntegration
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

open scoped ContDiff Manifold

namespace Specs.GeoEleven.D02.LieIIIExistence

universe u

/-- Every finite-dimensional real Lie algebra is the Lie algebra of a connected,
simply connected real Lie group, with a specified Lie algebra identification. -/
def exists_simplyConnectedIntegrationType : Prop :=
  ∀ (A : Type u) [LieRing A] [LieAlgebra ℝ A] [FiniteDimensional ℝ A],
    ∃ (E G : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
      (_ : FiniteDimensional ℝ E) (_ : Group G) (_ : TopologicalSpace G)
      (_ : T2Space G) (_ : SecondCountableTopology G) (_ : ConnectedSpace G)
      (_ : SimplyConnectedSpace G) (_ : ChartedSpace E G)
      (_ : IsManifold 𝓘(ℝ, E) ∞ G) (_ : LieGroup 𝓘(ℝ, E) ∞ G),
      Nonempty (MarkedIntegration.LieGroupMarkingValue E G A)

end Specs.GeoEleven.D02.LieIIIExistence

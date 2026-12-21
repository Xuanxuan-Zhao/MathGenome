import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.TangentLie
import Mathlib.Algebra.Lie.Solvable
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.GroupTheory.Solvable

open scoped ContDiff Manifold

namespace Specs.GeoEleven.SolvableIntegration

/-- A simply connected finite-dimensional real Lie group with solvable tangent Lie
algebra is solvable as an abstract group. -/
def isSolvableType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [SimplyConnectedSpace G],
    letI := TangentLie.tangentLieRingValue (E := E) (G := G)
    letI := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
    LieAlgebra.IsSolvable (GroupLieAlgebra 𝓘(ℝ, E) G) → Group.IsSolvable G

end Specs.GeoEleven.SolvableIntegration

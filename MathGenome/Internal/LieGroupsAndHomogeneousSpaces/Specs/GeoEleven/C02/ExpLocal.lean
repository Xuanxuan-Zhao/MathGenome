import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.Exponential
import Mathlib.Geometry.Manifold.LocalDiffeomorph

open Set
open scoped ContDiff Manifold

namespace Specs.GeoEleven.ExpLocal

set_option linter.overlappingInstances false

/-- The differential at zero is the identity from the tangent of the Lie
algebra at zero to the identity fiber used as the Lie algebra. -/
def mfderiv_exp_zeroType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun X : E => Exponential.expValue (G := G) X) 0 = ContinuousLinearMap.id ℝ E

/-- The forward map of the partial diffeomorphism is the exponential on its
open source. Its inverse on its open target is the local logarithm. -/
def exists_localLogType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    let expG : E → G := fun X => Exponential.expValue X
    ∃ d : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E G ∞,
      0 ∈ d.source ∧ (1 : G) ∈ d.target ∧ EqOn expG d d.source ∧
      LeftInvOn d.symm expG d.source ∧ RightInvOn d.symm expG d.target ∧
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) d.symm (1 : G) = ContinuousLinearMap.id ℝ E


end Specs.GeoEleven.ExpLocal

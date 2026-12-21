import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.InfinitesimalAdjoint
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.Exponential
import Mathlib.Analysis.Normed.Algebra.Exponential

open scoped ContDiff Manifold

namespace Specs.GeoEleven.AdExp

set_option linter.checkUnivs false in
def adOperatorType :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G],
    GroupLieAlgebra 𝓘(ℝ, E) G → E →L[ℝ] E

/-- The endomorphism `Y ↦ [X, Y]` in the coordinates of the tangent space at one. -/
noncomputable def adOperatorValue : adOperatorType := by
  intro E G _ _ _ _ _ _ _ X
  let L : E →ₗ[ℝ] E := InfinitesimalAdjoint.adValue (E := E) (G := G) X
  exact L.toContinuousLinearMap

/-- The adjoint of a group exponential equals the exponential of the adjoint
Lie algebra endomorphism. -/
def adjoint_expType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    ∀ X : GroupLieAlgebra 𝓘(ℝ, E) G,
      Adjoint.adjointLinearValue (E := E) (Exponential.expValue (E := E) X) =
        NormedSpace.exp (adOperatorValue (E := E) (G := G) X)

/-- Every subspace stable under `ad X` is carried onto itself by
`Ad (exp (t • X))` for every real time. -/
def adjoint_exp_submoduleType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    ∀ (X : GroupLieAlgebra 𝓘(ℝ, E) G) (S : Submodule ℝ E),
      (∀ y ∈ S, adOperatorValue (E := E) (G := G) X y ∈ S) →
      ∀ t : ℝ,
        S.map (Adjoint.adjointLinearValue (E := E)
          (Exponential.expValue (E := E) (t • X))).toLinearMap = S

end Specs.GeoEleven.AdExp

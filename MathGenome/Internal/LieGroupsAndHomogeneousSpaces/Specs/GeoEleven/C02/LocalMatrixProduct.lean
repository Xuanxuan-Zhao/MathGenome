import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.ExpLocal
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.LinearExp

open scoped ContDiff Manifold Matrix.Norms.Operator Topology

namespace Specs.GeoEleven.LocalMatrixProduct

attribute [local instance] LieRing.ofAssociativeRing

/-- A Lie algebra map to real matrices takes multiplication in local logarithmic
coordinates to the product of matrix exponentials. -/
def exp_log_mulType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    letI := TangentLie.tangentLieRingValue (E := E) (G := G)
    letI := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
    ∀ (n : ℕ) (ρ : GroupLieAlgebra 𝓘(ℝ, E) G →ₗ⁅ℝ⁆ Matrix (Fin n) (Fin n) ℝ)
      (d : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E G ∞),
      let expG : E → G := Exponential.expValue (G := G)
      0 ∈ d.source → Set.EqOn expG d d.source →
      ∀ᶠ p : E × E in 𝓝 (0, 0),
        expG p.1 * expG p.2 ∈ d.target ∧
        NormedSpace.exp (ρ (d.symm (expG p.1 * expG p.2))) =
          NormedSpace.exp (ρ p.1) * NormedSpace.exp (ρ p.2)

end Specs.GeoEleven.LocalMatrixProduct

import Mathlib.Geometry.Manifold.Algebra.LieGroup
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.OrbitTypes

open Set Topology
open scoped ContDiff Manifold

namespace Specs.GeoEleven.Frontier

open SmoothActions OrbitTypes

/-- A quotient stratum meeting the closure of a quotient stratum is contained in
that closure. For distinct strata the type of the second is strictly subconjugate
to the type of the first. -/
def quotientOrbitStratum_frontierType : Prop :=
  ∀ {E G F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [FiniteDimensional ℝ E] [T2Space G] [SecondCountableTopology G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [ChartedSpace F M] [MulAction G M]
    [FiniteDimensional ℝ F] [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ, F) ∞ M],
    SmoothLeftActionValue (E := E) (G := G) (M := M) 𝓘(ℝ, F) →
    ProperLeftActionValue G M → ∀ a b : LeftOrbitSpaceValue G M,
    let S := quotientOrbitStratumValue a
    let T := quotientOrbitStratumValue b
    orbitFrontierValue S T →
    S ⊆ closure T ∧
      (S ≠ T →
        orbitTypeSubconjugateValue (quotientOrbitTypeValue b) (quotientOrbitTypeValue a) ∧
        quotientOrbitTypeValue b ≠ quotientOrbitTypeValue a)

/-- The frontier condition and strict type comparison for the full inverse images
of the quotient strata. -/
def orbitStratum_frontierType : Prop :=
  ∀ {E G F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [FiniteDimensional ℝ E] [T2Space G] [SecondCountableTopology G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [ChartedSpace F M] [MulAction G M]
    [FiniteDimensional ℝ F] [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ, F) ∞ M],
    SmoothLeftActionValue (E := E) (G := G) (M := M) 𝓘(ℝ, F) →
    ProperLeftActionValue G M → ∀ x y : M,
    let q := leftOrbitProjectionValue (G := G) (M := M)
    let S := q ⁻¹' quotientOrbitStratumValue (q x)
    let T := q ⁻¹' quotientOrbitStratumValue (q y)
    orbitFrontierValue S T →
    S ⊆ closure T ∧
      (S ≠ T →
        orbitTypeSubconjugateValue (orbitTypeValue (G := G) y) (orbitTypeValue (G := G) x) ∧
        orbitTypeValue (G := G) y ≠ orbitTypeValue (G := G) x)

end Specs.GeoEleven.Frontier

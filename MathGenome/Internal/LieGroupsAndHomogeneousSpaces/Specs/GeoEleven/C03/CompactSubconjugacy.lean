import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.ComponentGeneration
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.OrbitTypes
import Mathlib.Order.Defs.Unbundled

open scoped ContDiff Manifold

namespace Specs.GeoEleven.CompactSubconjugacy

open OrbitTypes

def CompactOrbitTypeType.{u} : Type _ :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G], Type u

/-- Ambient conjugacy classes represented by compact subgroups. -/
def CompactOrbitTypeValue (G : Type*) [Group G] [TopologicalSpace G] : Type _ :=
  {a : OrbitTypeValue G // ∃ H : Subgroup G, IsCompact (H : Set G) ∧
    orbitTypeOfSubgroupValue H = a}

/-- An included compact subgroup conjugate to the larger subgroup is equal to it. -/
def eq_of_le_of_stabilizerConjugateType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    {H K : Subgroup G}, IsCompact (H : Set G) → H ≤ K →
      stabilizerConjugateValue H K → H = K

/-- Subconjugacy orders the ambient conjugacy classes of compact subgroups. -/
def compactOrbitTypeSubconjugate_isPartialOrderType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    IsPartialOrder (CompactOrbitTypeValue G) (fun a b =>
      orbitTypeSubconjugateValue a.val b.val)

end Specs.GeoEleven.CompactSubconjugacy

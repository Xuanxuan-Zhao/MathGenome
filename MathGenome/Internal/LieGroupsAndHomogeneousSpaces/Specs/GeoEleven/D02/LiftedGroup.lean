import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.LieGroups
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.CoverDefinitions
import Mathlib.Topology.Compactness.SigmaCompact

open scoped ContDiff Manifold

namespace GeoElevenSpecs.D02

/-- A group structure compatible with the covering topology, projection and basepoint. -/
def IsLiftedGroupLaw {C G : Type*} [TopologicalSpace C] [TopologicalSpace G] [Group G]
    (p : C → G) (e : C) (law : Group C) : Prop :=
  letI := law
  IsTopologicalGroup C ∧ (1 : C) = e ∧ ∀ x y : C, p (x * y) = p x * p y

namespace Expected

def existsUnique_liftedGroup : Prop :=
  ∀ {E G C : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [ConnectedSpace G] [TopologicalSpace C] (p : C → G) (e : C),
    BasedUniversalCover p e 1 → ∃! law : Group C, IsLiftedGroupLaw p e law

def liftedGroupTopology : Prop :=
  ∀ {E G C : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [ConnectedSpace G] [TopologicalSpace C] (p : C → G) (e : C),
    BasedUniversalCover p e 1 → T2Space C ∧ SecondCountableTopology C ∧ SigmaCompactSpace C

end Expected
end GeoElevenSpecs.D02

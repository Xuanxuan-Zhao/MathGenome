import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.UniversalCover
import Mathlib.Topology.Homotopy.Lifting

open scoped ContDiff Manifold unitInterval

namespace GeoElevenSpecs.D02

/-- Both conventions for the fundamental group identify the same loop with the
endpoint of its lift starting at the identity. -/
def HasLoopEndpointEquivalences {C G : Type*} [Group C] [Group G]
    [TopologicalSpace C] [TopologicalSpace G]
    (f : C →* G) (hf : IsCoveringMap f) : Prop :=
  ∃ (endpoint : Pi1 G (1 : G) ≃* f.ker)
    (endpointMathlib : FundamentalGroup G (1 : G) ≃* f.ker),
    (∀ a, endpointMathlib a.unop = endpoint a) ∧
    ∀ a : Path (1 : G) 1,
      (endpoint (P202Specs.Topology.loopClass a) : C) =
        hf.liftPath a 1 (a.source.trans f.map_one.symm) 1

namespace Expected

def loopEndpointEquivalences : Prop :=
  ∀ {C G : Type*} [Group C] [Group G]
    [TopologicalSpace C] [TopologicalSpace G] [IsTopologicalGroup C]
    [SimplyConnectedSpace C] (f : C →* G) (hf : IsCoveringMap f),
    f.ker ≤ Subgroup.center C → HasLoopEndpointEquivalences f hf

def universalCoverLieGroupWithLoops : Prop :=
  ∀ {E G C : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [ConnectedSpace G] [TopologicalSpace C] (p : C → G) (e : C)
    (_h : BasedUniversalCover p e 1),
    T2Space C ∧ SecondCountableTopology C ∧
    ∃ (law : Group C) (charts : ChartedSpace E C),
      IsLiftedGroupLaw p e law ∧
      (letI := law
       letI := charts
       IsManifold 𝓘(ℝ, E) ∞ C ∧
       ∃ (_ : LieGroup 𝓘(ℝ, E) ∞ C) (f : C →* G) (hf : IsCoveringMap f),
         (f : C → G) = p ∧ IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ p ∧
         DiscreteTopology f.ker ∧ f.ker ≤ Subgroup.center C ∧
         HasLoopEndpointEquivalences f hf) ∧
      ∀ (law' : Group C) (charts' : ChartedSpace E C),
        IsLiftedGroupLaw p e law' →
        (letI := charts'; IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ p) →
        law = law' ∧ _root_.GeoEleven.SameSmoothStructure
          𝓘(ℝ, E) 𝓘(ℝ, E) C charts charts'

end Expected
end GeoElevenSpecs.D02

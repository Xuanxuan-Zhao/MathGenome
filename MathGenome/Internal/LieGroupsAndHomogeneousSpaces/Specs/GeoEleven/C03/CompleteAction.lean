import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.ActionCover
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.SimplyConnectedSheet

open scoped ContDiff Manifold

namespace Specs.GeoEleven.CompleteAction

open _root_.GeoEleven.ActionLeaves

universe u v w z

/-- A complete infinitesimal right action integrates uniquely on the connected,
simply connected Lie group. The action is expressed by its operation `(m, g) ↦ m · g`.
Its fundamental field is the orbit differential at the identity. -/
def integrationType : Prop :=
  ∀ {E : Type u} {F : Type v} {G : Type w} {M : Type z}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [ChartedSpace E G]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace F M]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G] [IsManifold 𝓘(ℝ, F) ∞ M]
    [ConnectedSpace G] [SimplyConnectedSpace G],
    letI := TangentLie.tangentLieRingValue (E := E) (G := G)
    ∀ (ρ : FieldMap (E := E) (F := F) (G := G) (M := M)), IsInfinitesimalAction ρ →
    (∀ X, Fields.CompleteFieldValue 𝓘(ℝ, F) (ρ X)) →
    ∃! a : M → G → M,
      (∀ m, a m 1 = m) ∧
      (∀ m g h, a (a m g) h = a m (g * h)) ∧
      ContMDiff (𝓘(ℝ, F).prod 𝓘(ℝ, E)) 𝓘(ℝ, F) ∞ (fun p : M × G => a p.1 p.2) ∧
      ∀ X m, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (a m) (1 : G) X = ρ X m

end Specs.GeoEleven.CompleteAction

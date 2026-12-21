import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.SubalgebraLeaf
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.ExpLocal
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.AdExp
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.ImmersedSubgroup

open Set Filter
open scoped Manifold ContDiff Topology
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.LeafData

namespace Specs.GeoEleven.LeafGroup

universe u v

/-- The identity leaf of the translated Lie subalgebra is a connected immersed
Lie subgroup in its plaque topology. Ambient exponentiation gives intrinsic
identity coordinates and the image of every zero neighborhood generates it. -/
def existsLeafGroupType : Prop :=
  ∀ {E : Type u} {G : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G]
    [LieGroup 𝓘(ℝ, E) ∞ G],
    let I := 𝓘(ℝ, E)
    letI := TangentLie.tangentLieRingValue (E := E) (G := G)
    letI := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
    ∀ h : LieSubalgebra ℝ (GroupLieAlgebra I G),
      let V : Submodule ℝ E := h.toSubmodule
      let k := Module.finrank ℝ h
      let J := 𝓘(ℝ, Euclidean k)
      let expH : V → G := fun X => Exponential.expValue (E := E) (G := G) X.val
      ∃ (n : ℕ) (A : Set (ModelChart n .euclidean G))
        (L : _root_.GeoEleven.FrobeniusLeaves.Leaf
          (SubalgebraLeaf.planeValue h.toSubmodule) A k (1 : G)),
        let H := leafSet A k (1 : G)
        letI := leafTopology A k (1 : G)
        letI := L.charts
        letI := L.smooth
        letI := L.genome.topologicalManifold.hausdorff
        letI := L.genome.topologicalManifold.secondCountable
        ∃ (grp : Group H) (smoothGroup : letI := grp; LieGroup J ∞ H),
          letI := grp
          letI := smoothGroup
          ∃ S : ImmersedSubgroup.Inclusion (Euclidean k) H E G,
            (∀ x, S.inclusion x = x.val) ∧
            ImmersedSubgroup.algebraImageValue S = h.toSubmodule ∧
            (∃ d : PartialDiffeomorph 𝓘(ℝ, V) J V H ∞,
              0 ∈ d.source ∧ d 0 = 1 ∧ ∀ X ∈ d.source, (d X).val = expH X) ∧
            (∀ U ∈ 𝓝 (0 : V), (Subgroup.closure (expH '' U) : Set G) = H) ∧
            (∀ x : H, V.map (Adjoint.adjointLinearValue (E := E) x.val).toLinearMap = V)

end Specs.GeoEleven.LeafGroup

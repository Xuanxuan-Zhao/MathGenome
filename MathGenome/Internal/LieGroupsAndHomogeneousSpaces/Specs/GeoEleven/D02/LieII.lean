import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.TangentLie
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

open scoped ContDiff Manifold

namespace Specs.GeoEleven.LieII

/-- A Lie algebra homomorphism out of a simply connected Lie group integrates
to a unique smooth group homomorphism. Its image lies in the identity component. -/
def existsUnique_integratingHomType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [SimplyConnectedSpace G]
    {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [Group H] [TopologicalSpace H] [T2Space H] [SecondCountableTopology H]
    [ChartedSpace F H] [IsManifold 𝓘(ℝ, F) ∞ H] [LieGroup 𝓘(ℝ, F) ∞ H],
    letI := TangentLie.tangentLieRingValue (E := E) (G := G)
    letI := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
    letI := TangentLie.tangentLieRingValue (E := F) (G := H)
    letI := TangentLie.tangentLieAlgebraValue (E := F) (G := H)
    ∀ A : GroupLieAlgebra 𝓘(ℝ, E) G →ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, F) H,
      ∃ f : LieGroups.SmoothGroupHomValue (E := E) (F := F) G H,
        (∀ v, LieGroups.groupHomDifferentialValue (E := E) (F := F) f.val v = A v) ∧
        Set.range f.val ⊆ connectedComponent (1 : H) ∧
        ∀ u : LieGroups.SmoothGroupHomValue (E := E) (F := F) G H,
          (∀ v, LieGroups.groupHomDifferentialValue (E := E) (F := F) u.val v = A v) → u = f

end Specs.GeoEleven.LieII

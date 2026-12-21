import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.ClosedDirections
import Mathlib.Algebra.Lie.Solvable
import Mathlib.GroupTheory.Solvable
import Mathlib.Topology.Algebra.Group.Subgroup

open scoped ContDiff Manifold

namespace Specs.GeoEleven.RadicalMaximal

open _root_.GeoEleven

/-- The tangent Lie algebra of an abelian Lie group has zero bracket. -/
def abelianGroup_lieBracket_eq_zeroType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G]
    [LieGroup 𝓘(ℝ, E) ∞ G],
    letI := TangentLie.tangentLieRingValue (E := E) (G := G)
    (∀ a b : G, a * b = b * a) →
    ∀ x y : GroupLieAlgebra 𝓘(ℝ, E) G, ⁅x, y⁆ = 0

/-- The embedded Lie algebra of the closure of a solvable normal subgroup
is a solvable ideal in the ambient tangent Lie algebra. -/
def exists_solvableClosureLieIdealType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G]
    [LieGroup 𝓘(ℝ, E) ∞ G],
    letI := TangentLie.tangentLieRingValue (E := E) (G := G)
    letI := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
    ∀ (N : Subgroup G) [N.Normal] [Group.IsSolvable N],
      letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup (I := 𝓘(ℝ, E)) (n := ∞)
      ∃ J : LieIdeal ℝ (GroupLieAlgebra 𝓘(ℝ, E) G),
        (J : Set (GroupLieAlgebra 𝓘(ℝ, E) G)) =
          ClosedDirections.directionsValue N.topologicalClosure ∧ LieAlgebra.IsSolvable J

/-- Every connected solvable normal subgroup is contained in any closed subgroup
whose embedded Lie algebra contains the ambient solvable radical. -/
def connectedSolvableNormal_le_of_radical_leType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G]
    [LieGroup 𝓘(ℝ, E) ∞ G],
    letI := TangentLie.tangentLieRingValue (E := E) (G := G)
    letI := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
    ∀ (N H : Subgroup G) [N.Normal] [Group.IsSolvable N],
      IsConnected (N : Set G) → IsClosed (H : Set G) →
      (LieAlgebra.radical ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) :
        Set (GroupLieAlgebra 𝓘(ℝ, E) G)) ⊆ ClosedDirections.directionsValue H →
      N ≤ H

end Specs.GeoEleven.RadicalMaximal

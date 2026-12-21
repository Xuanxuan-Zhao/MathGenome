import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.ReductiveDefs
import Mathlib.LinearAlgebra.Eigenspace.Basic

open scoped ContDiff Manifold

noncomputable section

namespace Specs.GeoEleven.SymmetricEigenspaces

variable {G : Type*} [Group G]

/-- The subgroup of elements fixed by the automorphism. -/
def fixedSubgroupValue (σ : G ≃* G) : Subgroup G where
  carrier := { g | σ g = g }
  one_mem' := σ.map_one
  mul_mem' := by
    intro a b ha hb
    change σ a = a at ha
    change σ b = b at hb
    simp [map_mul, ha, hb]
  inv_mem' := by
    intro a ha
    change σ a = a at ha
    simp [map_inv, ha]

def fixedSubgroupType := ∀ {G : Type*} [Group G], (G ≃* G) → Subgroup G

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace G] [ChartedSpace E G]


/-- The real λ-eigenspace of the differential of σ at the identity. -/
def eigenspaceValue (σ : G ≃* G) (a : ℝ) : Submodule ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) :=
  Module.End.eigenspace (LieGroups.groupHomDifferentialValue (E := E) (F := E) σ.toMonoidHom).toLinearMap a

def eigenspaceType :=
  ∀ {G : Type*} [Group G] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace G] [ChartedSpace E G], (G ≃* G) → ℝ → Submodule ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)

/-- A continuous automorphism of a Hausdorff group has a closed fixed subgroup. -/
def fixedSubgroup_isClosedType : Prop :=
  ∀ {G : Type*} [Group G] [TopologicalSpace G] [T2Space G] (σ : G ≃* G),
    Continuous σ → IsClosed (fixedSubgroupValue σ : Set G)

/-- The identity component of the fixed subgroup uses the subspace topology. -/
def ContainsFixedIdentityComponent (σ : G ≃* G) (H : Subgroup G) : Prop :=
  (Subtype.val '' connectedComponent (1 : fixedSubgroupValue σ) : Set G) ⊆ (H : Set G)

/-- The closed fixed subgroup has Lie algebra the positive eigenspace. -/
def fixedSubgroup_lieAlgebraType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    (σ : G ≃* G), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ σ →
      ReductiveDefs.subgroupLieSubmoduleValue (E := E) (fixedSubgroupValue σ) =
        eigenspaceValue (E := E) σ 1

/-- Every intermediate subgroup is closed and has the same positive eigenspace as its Lie algebra. -/
def intermediate_closed_lieAlgebraType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    (σ : G ≃* G), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ σ →
    ∀ H : Subgroup G, ContainsFixedIdentityComponent σ H → H ≤ fixedSubgroupValue σ →
      IsClosed (H : Set G) ∧
        ReductiveDefs.subgroupLieSubmoduleValue (E := E) H = eigenspaceValue (E := E) σ 1

/-- The negative eigenspace is a reductive complement, with the symmetric-pair bracket rules. -/
def exists_reductivePresentationType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    letI := TangentLie.tangentLieRingValue (E := E) (G := G)
    ∀ (σ : G ≃* G), Function.Involutive σ → ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ σ →
    ∀ H : Subgroup G, ContainsFixedIdentityComponent σ H → H ≤ fixedSubgroupValue σ →
    ∃ P : ReductiveDefs.ReductivePresentationValue (E := E) H,
      P.m = eigenspaceValue (E := E) σ (-1) ∧
      (∀ x y : (GroupLieAlgebra 𝓘(ℝ, E) G), x ∈ ReductiveDefs.subgroupLieSubmoduleValue (E := E) H → y ∈ P.m →
        ⁅x, y⁆ ∈ P.m) ∧
      (∀ x y : (GroupLieAlgebra 𝓘(ℝ, E) G), x ∈ P.m → y ∈ P.m →
        ⁅x, y⁆ ∈ ReductiveDefs.subgroupLieSubmoduleValue (E := E) H)

end Specs.GeoEleven.SymmetricEigenspaces

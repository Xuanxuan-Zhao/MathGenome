import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.Adjoint
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Algebra.BigOperators.Fin

open scoped ContDiff Manifold Topology BigOperators commutatorElement

namespace Specs.GeoEleven.CommutatorNeighborhood

def commutatorProductType : Type _ :=
  ∀ {G : Type*} [Group G] {m : ℕ}, (Fin m → G) → (Fin m → G) → G

/-- The product is ordered by the list of indices, since (G) may be nonabelian. -/
def commutatorProductValue : commutatorProductType :=
  fun {G} _ {m} k x => (List.ofFn fun i => ⁅x i, k i⁆).prod

/-- The derivative at the identity tuple in the tangent coordinates of the product charts. -/
def mfderiv_commutatorProductType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    {m : ℕ} (k : Fin m → G) (X : Fin m → E),
    mfderiv (ModelWithCorners.pi fun _ : Fin m => 𝓘(ℝ, E)) 𝓘(ℝ, E)
      (commutatorProductValue k) (1 : Fin m → G) X =
      (∑ i, (X i - Adjoint.adjointLinearValue (E := E) (k i) (X i)) : E)

/-- If the indicated ranges span the tangent Lie algebra, the commutator product
has image containing an identity neighborhood, which lies in the abstract
commutator subgroup. The index set can be empty. -/
def commutatorNeighborhoodType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    {m : ℕ} (k : Fin m → G),
    (⨆ i, LinearMap.range
      (ContinuousLinearMap.id ℝ E - Adjoint.adjointLinearValue (E := E) (k i)).toLinearMap)
      = ⊤ →
    Set.range (commutatorProductValue k) ∈ 𝓝 (1 : G) ∧
      (commutator G : Set G) ∈ 𝓝 (1 : G)

end Specs.GeoEleven.CommutatorNeighborhood

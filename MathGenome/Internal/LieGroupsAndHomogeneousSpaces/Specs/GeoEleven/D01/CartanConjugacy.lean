import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.Adjoint
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.RestrictedRegular

open scoped ContDiff Manifold

set_option backward.isDefEq.respectTransparency false
set_option linter.overlappingInstances false

namespace Specs.GeoEleven.D01.CartanConjugacy

open CartanData RestrictedRootDefs

section

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace E G]

local notation "L" => GroupLieAlgebra 𝓘(ℝ, E) G

/-- The adjoint action on the identity tangent space. -/
noncomputable abbrev adjointMap (g : G) : L →ₗ[ℝ] L :=
  (Adjoint.adjointLinearValue (E := E) g).toLinearMap

/-- Membership in the full preimage of the fixed subgroup in the adjoint group. -/
abbrev inCompactSubgroup [LieRing L] [LieAlgebra ℝ L] (d : Data L) (g : G) : Prop :=
  ∀ x : L, d.theta (adjointMap g x) = adjointMap g (d.theta x)

variable [FiniteDimensional ℝ E] [T2Space G] [SecondCountableTopology G]
  [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G] [ConnectedSpace G]

/-- Every element of the negative eigenspace is conjugate into the chosen
maximal abelian subspace by an element of the Cartan compact subgroup. -/
def elementConjugacyConclusion : Prop :=
  letI : FiniteDimensional ℝ L := inferInstanceAs (FiniteDimensional ℝ E)
  letI := TangentLie.tangentLieRingValue (E := E) (G := G)
  letI := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  ∀ (d : Data L), (Subgroup.center G : Set G).Finite →
    ∀ (a : Submodule ℝ L), isMaximalAbelianValue L d a →
    ∀ y ∈ pValue L d, ∃ k : G, inCompactSubgroup d k ∧ adjointMap k y ∈ a

/-- The Cartan compact subgroup conjugates any maximal abelian subspace of
the negative eigenspace onto any other. -/
def subspaceConjugacyConclusion : Prop :=
  letI : FiniteDimensional ℝ L := inferInstanceAs (FiniteDimensional ℝ E)
  letI := TangentLie.tangentLieRingValue (E := E) (G := G)
  letI := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  ∀ (d : Data L), (Subgroup.center G : Set G).Finite →
    ∀ (a b : Submodule ℝ L), isMaximalAbelianValue L d a → isMaximalAbelianValue L d b →
      ∃ k : G, inCompactSubgroup d k ∧ b.map (adjointMap k) = a

/-- The rank has the same value for every choice of maximal abelian subspace. -/
def rankConclusion : Prop :=
  letI : FiniteDimensional ℝ L := inferInstanceAs (FiniteDimensional ℝ E)
  letI := TangentLie.tangentLieRingValue (E := E) (G := G)
  letI := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  ∀ (d : Data L), (Subgroup.center G : Set G).Finite →
    ∀ (a b : Submodule ℝ L) (ha : isMaximalAbelianValue L d a)
      (hb : isMaximalAbelianValue L d b), rankValue L d a ha = rankValue L d b hb

end

def ElementConjugacy : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G]
    [LieGroup 𝓘(ℝ, E) ∞ G] [ConnectedSpace G], elementConjugacyConclusion (E := E) (G := G)

def SubspaceConjugacy : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G]
    [LieGroup 𝓘(ℝ, E) ∞ G] [ConnectedSpace G], subspaceConjugacyConclusion (E := E) (G := G)

def RankIndependent : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G]
    [LieGroup 𝓘(ℝ, E) ∞ G] [ConnectedSpace G], rankConclusion (E := E) (G := G)

end Specs.GeoEleven.D01.CartanConjugacy

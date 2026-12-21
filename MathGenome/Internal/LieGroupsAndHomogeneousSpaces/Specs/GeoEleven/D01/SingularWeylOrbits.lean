import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.CartanConjugacy
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.RestrictedWeyl
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.ClosedSubgroup
import Mathlib.Topology.Algebra.Group.Subgroup

open scoped ContDiff Manifold

noncomputable section

namespace Specs.GeoEleven.D01.SingularWeylOrbits

open CartanData CartanConjugacy RestrictedWeyl RestrictedRootDefs
open _root_.GeoEleven

set_option linter.overlappingInstances false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] AutomorphismLie.coordinateNorm AutomorphismLie.coordinateNormedSpace
  AutomorphismLie.endComplete

/-- The stabilizer of a Lie algebra element inside the Cartan compact subgroup,
viewed as a subgroup of the original Lie group. -/
def stabilizer {G : Type*} [Group G] {M : Type*} [LieRing M] [LieAlgebra ℝ M] [FiniteDimensional ℝ M]
    (d : Data M) (A : G →* AutomorphismLie.identityComponentValue M) (Y : M) : Subgroup G :=
  ((MulAction.stabilizer (M ≃ₗ[ℝ] M) Y).comap (cartanActionValue d A)).map
    (cartanSubgroupValue d A).subtype

/-- An ambient submodule is the image of the embedded subgroup's Lie
algebra by the differential of inclusion. -/
def IsEmbeddedLieAlgebra {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    (H : Subgroup G) (V : Submodule ℝ E) : Prop :=
  let L := GroupLieAlgebra 𝓘(ℝ, E) G
  letI := TangentLie.tangentLieRingValue (E := E) (G := G)
  letI := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  ∃ T : LieSubalgebra ℝ L, T.toSubmodule = V ∧
    let F : Submodule ℝ E := T.toSubmodule
    let J := 𝓘(ℝ, F)
    ∃ c : ChartedSpace F H,
      letI := c
      ∃ (m : IsManifold J ∞ H) (g : LieGroup J ∞ H),
        letI := m
        letI := g
        letI := TangentLie.tangentLieRingValue (E := F) (G := H)
        letI := TangentLie.tangentLieAlgebraValue (E := F) (G := H)
        SmoothEmbedding J 𝓘(ℝ, E) (H.subtype : H → G) ∧
          ∃ e : GroupLieAlgebra J H ≃ₗ⁅ℝ⁆ T,
            ∀ v, (e v : L) = LieGroups.groupHomDifferentialValue H.subtype v

/-- The stabilizer and its identity component are closed embedded subgroups
with the same ambient Lie algebra `𝔨 ∩ Z_𝔤(Y)`. -/
def StabilizerLieAlgebra : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G]
    [LieGroup 𝓘(ℝ, E) ∞ G] [ConnectedSpace G],
  let L := GroupLieAlgebra 𝓘(ℝ, E) G
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓘(ℝ, E)) ∞
  letI : FiniteDimensional ℝ L := inferInstanceAs (FiniteDimensional ℝ E)
  letI := TangentLie.tangentLieRingValue (E := E) (G := G)
  letI := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  ∀ (d : Data L), (Subgroup.center G : Set G).Finite →
    ∀ (A : G →* AutomorphismLie.identityComponentValue L),
      (∀ g x, (A g).val.val x = adjointMap g x) →
      ∀ Y : L,
        let S := stabilizer d A Y
        let H : Subgroup G := (Subgroup.connectedComponentOfOne S).map S.subtype
        let V := kValue L d ⊓ LinearMap.ker (LieAlgebra.ad ℝ L Y)
        IsClosed (S : Set G) ∧ IsClosed (H : Set G) ∧
          IsEmbeddedLieAlgebra (E := E) S V ∧ IsEmbeddedLieAlgebra (E := E) H V

/-- A conjugating element can be corrected by the identity component of the
stabilizer to normalize the maximal abelian subspace, even on the walls. -/
def Normalize : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G]
    [LieGroup 𝓘(ℝ, E) ∞ G] [ConnectedSpace G],
  let L := GroupLieAlgebra 𝓘(ℝ, E) G
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓘(ℝ, E)) ∞
  letI : FiniteDimensional ℝ L := inferInstanceAs (FiniteDimensional ℝ E)
  letI := TangentLie.tangentLieRingValue (E := E) (G := G)
  letI := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  ∀ (d : Data L), (Subgroup.center G : Set G).Finite →
    ∀ (A : G →* AutomorphismLie.identityComponentValue L),
      (∀ g x, (A g).val.val x = adjointMap g x) →
      ∀ (a : Submodule ℝ L), isMaximalAbelianValue L d a →
        ∀ (X Y : a) (k : cartanSubgroupValue d A), cartanActionValue d A k X = (Y : L) →
          ∃ h : Subgroup.connectedComponentOfOne (stabilizer d A (Y : L)),
            ∃ hk : normalizerValue (cartanActionValue d A) a,
              ((hk.val : cartanSubgroupValue d A) : G) = (h.val : G) * (k : G) ∧
              restrictionValue (cartanActionValue d A) a hk X = Y

/-- On the maximal abelian subspace the Weyl orbits are exactly the
intersections with the orbits of the compact Cartan subgroup. -/
def OrbitEquivalence : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G]
    [LieGroup 𝓘(ℝ, E) ∞ G] [ConnectedSpace G],
  let L := GroupLieAlgebra 𝓘(ℝ, E) G
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓘(ℝ, E)) ∞
  letI : FiniteDimensional ℝ L := inferInstanceAs (FiniteDimensional ℝ E)
  letI := TangentLie.tangentLieRingValue (E := E) (G := G)
  letI := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  ∀ (d : Data L), (Subgroup.center G : Set G).Finite →
    ∀ (A : G →* AutomorphismLie.identityComponentValue L),
      (∀ g x, (A g).val.val x = adjointMap g x) →
      ∀ (a : Submodule ℝ L), isMaximalAbelianValue L d a →
        ∀ X Y : a,
          (∃ k : cartanSubgroupValue d A, cartanActionValue d A k X = (Y : L)) ↔
            ∃ w : WeylGroupValue (cartanActionValue d A) a,
              actionValue (cartanActionValue d A) a w X = Y

end Specs.GeoEleven.D01.SingularWeylOrbits

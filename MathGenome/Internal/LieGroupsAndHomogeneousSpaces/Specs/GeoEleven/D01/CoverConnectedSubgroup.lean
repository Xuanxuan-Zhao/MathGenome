import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.ClosedSubgroup
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.SimplyConnectedSheet

open Set
open scoped ContDiff Manifold

namespace Specs.GeoEleven.CoverConnectedSubgroup

open _root_.GeoEleven

/-- The identity component of the full preimage, regarded as a subgroup of the source. -/
abbrev preimageIdentityComponent {G B : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Group B] (p : G →* B) (H : Subgroup B) : Subgroup G :=
  (Subgroup.connectedComponentOfOne (H.comap p)).map (H.comap p).subtype

/-- The identity component of the preimage is a closed embedded lift. Its Lie algebra
is the inverse image of the downstairs Lie algebra, and the projection is a diffeomorphism
in the embedded structures. The downstairs structure agrees with any given embedded one. -/
def coverConnectedSubgroupType : Prop :=
  ∀ {E F G B : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [Group B] [TopologicalSpace B] [T2Space B] [SecondCountableTopology B]
    [ChartedSpace F B] [IsManifold 𝓘(ℝ, F) ∞ B] [LieGroup 𝓘(ℝ, F) ∞ B],
    letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
    letI := TangentLie.tangentLieRingValue (E := E) (G := G)
    letI := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
    letI := TangentLie.tangentLieRingValue (E := F) (G := B)
    letI := TangentLie.tangentLieAlgebraValue (E := F) (G := B)
    ∀ (p : G →* B), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ p → IsCoveringMap p →
      Function.Bijective (LieGroups.groupHomDifferentialValue (E := E) (F := F) p) →
    ∀ (H : Subgroup B), IsClosed (H : Set B) → SimplyConnectedSpace H →
      let K := preimageIdentityComponent p H
      IsClosed (K : Set G) ∧ ConnectedSpace K ∧ SimplyConnectedSpace K ∧
      ∃ (L : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
        (M : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, F) B)),
        (L : Set (GroupLieAlgebra 𝓘(ℝ, E) G)) =
          LieGroups.groupHomDifferentialValue (E := E) (F := F) p ⁻¹'
            (M : Set (GroupLieAlgebra 𝓘(ℝ, F) B)) ∧
        (M : Set (GroupLieAlgebra 𝓘(ℝ, F) B)) = ClosedDirections.directionsValue H ∧
        let A : Submodule ℝ E := L.toSubmodule
        let D : Submodule ℝ F := M.toSubmodule
        ∃ (c : ChartedSpace A K) (d : ChartedSpace D H),
          letI := c
          letI := d
          ∃ (mK : IsManifold 𝓘(ℝ, A) ∞ K) (mH : IsManifold 𝓘(ℝ, D) ∞ H)
            (gK : LieGroup 𝓘(ℝ, A) ∞ K) (gH : LieGroup 𝓘(ℝ, D) ∞ H),
            letI := mK
            letI := mH
            letI := gK
            letI := gH
            letI := TangentLie.tangentLieRingValue (E := A) (G := K)
            letI := TangentLie.tangentLieAlgebraValue (E := A) (G := K)
            letI := TangentLie.tangentLieRingValue (E := D) (G := H)
            letI := TangentLie.tangentLieAlgebraValue (E := D) (G := H)
            SmoothEmbedding 𝓘(ℝ, A) 𝓘(ℝ, E) (K.subtype : K → G) ∧
            SmoothEmbedding 𝓘(ℝ, D) 𝓘(ℝ, F) (H.subtype : H → B) ∧
            (∃ e : GroupLieAlgebra 𝓘(ℝ, A) K ≃ₗ⁅ℝ⁆ L,
              ∀ v, (e v : GroupLieAlgebra 𝓘(ℝ, E) G) =
                LieGroups.groupHomDifferentialValue K.subtype v) ∧
            (∃ e : GroupLieAlgebra 𝓘(ℝ, D) H ≃ₗ⁅ℝ⁆ M,
              ∀ v, (e v : GroupLieAlgebra 𝓘(ℝ, F) B) =
                LieGroups.groupHomDifferentialValue H.subtype v) ∧
            (∀ {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
              [FiniteDimensional ℝ P] (d' : ChartedSpace P H),
              (letI := d'
               IsManifold 𝓘(ℝ, P) ∞ H ∧
                 SmoothEmbedding 𝓘(ℝ, P) 𝓘(ℝ, F) (H.subtype : H → B)) →
              SameSmoothStructure 𝓘(ℝ, P) 𝓘(ℝ, D) H d' d) ∧
            ∃ e : Diffeomorph 𝓘(ℝ, A) 𝓘(ℝ, D) K H ∞,
              ∀ x, (e x : B) = p (x : G)

end Specs.GeoEleven.CoverConnectedSubgroup

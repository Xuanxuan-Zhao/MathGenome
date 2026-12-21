import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.Slice
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.CompactSubconjugacy
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.EmbeddedCharts

open Set Topology MulOpposite
open scoped ContDiff Manifold Pointwise

namespace Specs.GeoEleven.StratumCharts

open SmoothActions OrbitTypes CosetPrincipal SliceLocal
open AssociatedBundle (Total mk)

def sliceStabilizer {G B : Type*} [Group G] (H : Subgroup G) [MulAction H B]
    (v : B) : Subgroup G :=
  (MulAction.stabilizer H v).map H.subtype

/-- The fixed normal directions form a real linear subspace. -/
def fixedDirections {H V : Type*} [Group H] [AddCommGroup V] [Module ℝ V]
    (ρ : H →* (V ≃ₗ[ℝ] V)) : Submodule ℝ V where
  carrier := {v | ∀ h, ρ h v = v}
  zero_mem' := fun h => map_zero (ρ h)
  add_mem' := by
    intro v w hv hw h
    rw [map_add, hv h, hw h]
  smul_mem' := by
    intro a v hv h
    rw [map_smul, hv h]

def slicePointStabilizerType : Prop :=
  ∀ {G B : Type*} [Group G] (H : Subgroup G) [MulAction H B] (g : G) (v : B),
    letI := rightMulAction H
    { a : G | leftTranslate H a (mk (H := H) g v) = mk (H := H) g v } =
      (↑(MulAut.conj g • sliceStabilizer H v) : Set G)

/-- Representatives of the type of H are exactly the fixed points of the slice action. -/
def slicePoint_hasType_iffType : Prop :=
  ∀ {E G B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    (H : Subgroup G), IsCompact (H : Set G) →
    ∀ [TopologicalSpace B] [T2Space B] [MulAction H B] [ContinuousSMul H B]
      (g : G) (v : B),
    orbitTypeOfSubgroupValue (MulAut.conj g • sliceStabilizer H v) =
      orbitTypeOfSubgroupValue H ↔ ∀ h : H, h • v = v

/-- The fixed part of a linear slice is an open subset of its fixed subspace. -/
def fixedBall {H V : Type*} [Group H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ρ : H →* (V ≃ₗ[ℝ] V)) (B : TopologicalSpace.Opens V) :
    TopologicalSpace.Opens (fixedDirections ρ) :=
  ⟨Subtype.val ⁻¹' (B : Set V), B.isOpen.preimage continuous_subtype_val⟩

/-- The fixed part of the associated quotient has the product topology. Its
orbit quotient is identified with the fixed ball by the second projection. -/
def sliceFixedProductType : Prop :=
  ∀ {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (H : Subgroup G) (ρ : H →* (V ≃ₗ[ℝ] V)) (b : LinearMap.BilinForm ℝ V)
    (r : ℝ) (hi : ∀ h v w, b (ρ h v) (ρ h w) = b v w)
    (hB : IsOpen (normalBall b r)),
    let B : TopologicalSpace.Opens V := ⟨normalBall b r, hB⟩
    let A := fixedBall ρ B
    let i : A → B := fun v => ⟨v.val.val, v.property⟩
    letI := rightMulAction H
    letI : MulAction H B := ballAction ρ b r hi
    let L : Set (Total H G B) := Set.range (fun p : G × A => mk (H := H) p.1 (i p.2))
    let S : Set (LeftOrbitSpaceValue H B) :=
      Set.range (leftOrbitProjectionValue (G := H) ∘ i)
    ∃ (e : (G ⧸ H) × A ≃ₜ L) (f : A ≃ₜ S),
      (∀ (g : G) (v : A), (e ((g : G ⧸ H), v)).val = mk (H := H) g (i v)) ∧
      ∀ v, (f v).val = leftOrbitProjectionValue (G := H) (i v)

def properOrbitQuotientTopologyType : Prop :=
  ∀ {G M : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace M]
    [T2Space M] [SecondCountableTopology M] [MulAction G M],
    ProperLeftActionValue G M →
    IsOpenQuotientMap (leftOrbitProjectionValue (G := G) (M := M)) ∧
      T2Space (LeftOrbitSpaceValue G M) ∧ SecondCountableTopology (LeftOrbitSpaceValue G M)

/-- The inverse image of each connected orbit-type component has an adapted
ambient atlas. On that component the orbit projection is a submersion for a
unique smooth structure on the induced topology. -/
def exists_orbitStratumManifoldType : Prop :=
  ∀ {E G F M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M] [MulAction G M],
    SmoothLeftActionValue (E := E) (G := G) (M := M) 𝓘(ℝ, F) →
    ProperLeftActionValue G M → ∀ q : LeftOrbitSpaceValue G M,
    let S := quotientOrbitStratumValue q
    let p := leftOrbitProjectionValue (G := G) (M := M)
    let L := p ⁻¹' S
    let π : L → S := fun x => ⟨p x.val, x.property⟩
    ∃ (a c d : ℕ) (C : ChartedSpace (_root_.GeoEleven.RankCoordinates a c) L)
      (D : ChartedSpace (EuclideanSpace ℝ (Fin a)) S),
      _root_.GeoEleven.IsSliceAtlas (E := F) (EuclideanSpace ℝ (Fin d)) L C ∧
      (letI := C
       letI := D
       IsManifold 𝓘(ℝ, _root_.GeoEleven.RankCoordinates a c) ∞ L ∧
       IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin a)) ∞ S ∧
       _root_.GeoEleven.SmoothEmbedding 𝓘(ℝ, _root_.GeoEleven.RankCoordinates a c) 𝓘(ℝ, F)
         (Subtype.val : L → M) ∧
       Function.Surjective π ∧
       _root_.GeoEleven.SmoothSubmersion 𝓘(ℝ, _root_.GeoEleven.RankCoordinates a c)
         𝓘(ℝ, EuclideanSpace ℝ (Fin a)) π) ∧
      ∀ {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
        (D' : ChartedSpace K S),
        (letI := C
         letI := D'
         IsManifold 𝓘(ℝ, K) ∞ S ∧
           _root_.GeoEleven.SmoothSubmersion 𝓘(ℝ, _root_.GeoEleven.RankCoordinates a c)
             𝓘(ℝ, K) π) →
        _root_.GeoEleven.SameSmoothStructure 𝓘(ℝ, K) 𝓘(ℝ, EuclideanSpace ℝ (Fin a)) S D' D

end Specs.GeoEleven.StratumCharts

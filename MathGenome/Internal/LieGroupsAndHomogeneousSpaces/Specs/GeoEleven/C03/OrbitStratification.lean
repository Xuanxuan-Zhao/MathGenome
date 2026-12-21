import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.StratumCharts
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.LocalFiniteness
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.Frontier

open Set
open scoped ContDiff Manifold

namespace Specs.GeoEleven.OrbitStratification

open SmoothActions OrbitTypes
open _root_.GeoEleven (RankCoordinates IsSliceAtlas SmoothEmbedding SmoothSubmersion
  SameSmoothStructure)

/-- C03.07. For a proper smooth action, the connected components of each orbit-type
locus in the quotient and their full inverse images are locally finite. The inverse
images have embedded smooth structures, and each quotient component has the unique
smooth structure making its restricted orbit projection a submersion. Both families
satisfy the frontier condition with strict increase of type. -/
def orbitStratificationType : Prop :=
  ∀ {E G F M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M] [MulAction G M],
    SmoothLeftActionValue (E := E) (G := G) (M := M) 𝓘(ℝ, F) →
    ProperLeftActionValue G M →
    let Q := LeftOrbitSpaceValue G M
    let p := leftOrbitProjectionValue (G := G) (M := M)
    let S := quotientOrbitStratumValue (G := G) (M := M)
    let L := fun q => p ⁻¹' S q
    LocallyFinite (fun s : quotientOrbitStrataValue G M => (s : Set Q)) ∧
    LocallyFinite (fun s : orbitStrataValue G M => (s : Set M)) ∧
    (∀ q : Q,
      let π : L q → S q := fun x => ⟨p x.val, x.property⟩
      T2Space (S q) ∧ SecondCountableTopology (S q) ∧
      ∃ (a c d : ℕ) (C : ChartedSpace (RankCoordinates a c) (L q))
        (D : ChartedSpace (EuclideanSpace ℝ (Fin a)) (S q)),
        IsSliceAtlas (E := F) (EuclideanSpace ℝ (Fin d)) (L q) C ∧
        (letI := C
         letI := D
         IsManifold 𝓘(ℝ, RankCoordinates a c) ∞ (L q) ∧
         IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin a)) ∞ (S q) ∧
         SmoothEmbedding 𝓘(ℝ, RankCoordinates a c) 𝓘(ℝ, F) (Subtype.val : L q → M) ∧
         Function.Surjective π ∧
         SmoothSubmersion 𝓘(ℝ, RankCoordinates a c) 𝓘(ℝ, EuclideanSpace ℝ (Fin a)) π) ∧
        ∀ {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
          (D' : ChartedSpace K (S q)),
          (letI := C
           letI := D'
           IsManifold 𝓘(ℝ, K) ∞ (S q) ∧
           SmoothSubmersion 𝓘(ℝ, RankCoordinates a c) 𝓘(ℝ, K) π) →
          SameSmoothStructure 𝓘(ℝ, K) 𝓘(ℝ, EuclideanSpace ℝ (Fin a)) (S q) D' D) ∧
    (∀ a b : Q, orbitFrontierValue (S a) (S b) →
      S a ⊆ closure (S b) ∧
        (S a ≠ S b →
          orbitTypeSubconjugateValue (quotientOrbitTypeValue b) (quotientOrbitTypeValue a) ∧
          quotientOrbitTypeValue b ≠ quotientOrbitTypeValue a)) ∧
    ∀ x y : M, orbitFrontierValue (L (p x)) (L (p y)) →
      L (p x) ⊆ closure (L (p y)) ∧
        (L (p x) ≠ L (p y) →
          orbitTypeSubconjugateValue (orbitTypeValue (G := G) y) (orbitTypeValue (G := G) x) ∧
          orbitTypeValue (G := G) y ≠ orbitTypeValue (G := G) x)

end Specs.GeoEleven.OrbitStratification

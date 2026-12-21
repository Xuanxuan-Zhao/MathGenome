import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.OrbitImmersion
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.RankForms

open Function Set
open scoped ContDiff Manifold

namespace Specs.GeoEleven.ProperOrbit

open _root_.GeoEleven
open SmoothActions

/-- Every stabilizer of a proper action on a topological space is compact. -/
def properLeftStabilizer_isCompactType : Prop :=
  ∀ {G M : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace M] [MulAction G M],
    ProperLeftActionValue G M → ∀ x : M, IsCompact (leftStabilizerValue (G := G) x : Set G)

/-- For a proper smooth action the canonical coset quotient parametrizes the closed
orbit by a proper smooth embedding. The ambient charts exhibit its embedded
submanifold structure, and the embedding identifies its tangent image with the
range of the original orbit differential at each representative. -/
def exists_properLeftOrbitEmbeddingType : Prop :=
  ∀ {E G F M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [FiniteDimensional ℝ E] [T2Space G] [SecondCountableTopology G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [ChartedSpace F M] [MulAction G M]
    [FiniteDimensional ℝ F] [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ, F) ∞ M],
    SmoothLeftActionValue (E := E) (G := G) (M := M) 𝓘(ℝ, F) →
    ProperLeftActionValue G M → ∀ x : M,
    let H := leftStabilizerValue (G := G) x
    T2Space (G ⧸ H) ∧ SecondCountableTopology (G ⧸ H) ∧
    ∃ A B : Submodule ℝ E,
      (A : Set E) = ClosedDirections.directionsValue H ∧ IsCompl A B ∧
      ∃ c : ChartedSpace B (G ⧸ H),
        letI := c
        let π : G → G ⧸ H := QuotientGroup.mk
        IsManifold 𝓘(ℝ, B) ∞ (G ⧸ H) ∧
        SmoothSubmersion 𝓘(ℝ, E) 𝓘(ℝ, B) π ∧
        ∃ j : G ⧸ H → M,
          j ∘ π = leftOrbitMapValue x ∧
          SmoothEmbedding 𝓘(ℝ, B) 𝓘(ℝ, F) j ∧ IsProperMap j ∧
          IsClosed (range j) ∧ range j = MulAction.orbit G x ∧
          (∀ (g : G) (q : G ⧸ H), j (g • q) = g • j q) ∧
          (∀ q : G ⧸ H,
            let r := Module.finrank ℝ B
            let C := RankCoordinates r (Module.finrank ℝ F - r)
            ∃ (b : PartialDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, C) M C ∞) (V : Set M),
              IsOpen V ∧ j q ∈ V ∧ V ⊆ b.source ∧ b (j q) = 0 ∧
              ∀ y ∈ V, y ∈ range j ↔ (b y).2 = 0) ∧
          ∀ g : G,
            Set.range (fun v : B => (show F from mfderiv 𝓘(ℝ, B) 𝓘(ℝ, F) j (π g) v)) =
            Set.range (fun v : E => (show F from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (leftOrbitMapValue x) g v))

end Specs.GeoEleven.ProperOrbit

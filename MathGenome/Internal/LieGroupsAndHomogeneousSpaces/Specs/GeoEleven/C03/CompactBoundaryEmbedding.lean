import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.Manifolds

open scoped ContDiff Manifold

namespace Specs.GeoEleven.CompactBoundaryEmbedding

open _root_.GeoEleven

/-- A compact manifold whose chart transitions extend smoothly to ambient neighborhoods
admits a Euclidean embedding with the same local extension property. This applies in
particular to the ordinary half-space models. -/
def exists_ambientSmoothEmbedding_euclidean_of_compactType : Prop :=
  ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H}, HasAmbientSmoothAtlas I M →
    ∃ (d : ℕ) (i : M → EuclideanSpace ℝ (Fin d)),
      AmbientSmooth I (𝓡 d) i ∧ SmoothEmbedding I (𝓡 d) i

/-- The boundaryless case uses the ordinary smooth manifold hypothesis, including in
dimension zero. -/
def exists_smoothEmbedding_euclidean_of_compactType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M],
    ∃ (d : ℕ) (i : M → EuclideanSpace ℝ (Fin d)),
      AmbientSmooth 𝓘(ℝ, E) (𝓡 d) i ∧ SmoothEmbedding 𝓘(ℝ, E) (𝓡 d) i

end Specs.GeoEleven.CompactBoundaryEmbedding

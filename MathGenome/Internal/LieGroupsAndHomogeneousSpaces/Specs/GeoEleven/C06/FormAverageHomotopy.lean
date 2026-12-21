import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.FormAverage

open Set MeasureTheory
open scoped ContDiff Manifold

namespace Specs.GeoEleven.FormAverageHomotopy

open Specs.GeoEleven.DeRhamAlgebra Specs.GeoEleven.FormAverage

variable {E F H G M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [Group G] [TopologicalSpace G] [ChartedSpace E G]
  [T2Space G] [CompactSpace G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace M] [ChartedSpace H M] [MulAction G M]
  {I : ModelWithCorners ℝ F H}

/-- A degree-lowering linear homotopy on the full complex. The map out of
degree zero into degree minus one is the zero map. -/
def IsAveragingHomotopy (C : Construction I (actionMaps (M := M) G))
    (A : ChainProjection (E := E) I C)
    (K : ∀ q, C.full.forms (q + 1) →ₗ[ℝ] C.full.forms q) : Prop :=
  (∀ α : C.full.forms 0,
    K 0 (C.full.d 0 α) = C.inclusion.forms 0 (A.project 0 α) - α) ∧
  ∀ q (α : C.full.forms (q + 1)),
    C.full.d q (K q α) + K (q + 1) (C.full.d (q + 1) α) =
      C.inclusion.forms (q + 1) (A.project (q + 1) α) - α

/-- Haar projection and the identity are chain homotopic, including the
ordinary boundary convention through local ambient extensions. -/
def exists_averagingHomotopyType : Prop :=
  ∀ {E F H G M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H] [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [T2Space G] [SecondCountableTopology G] [CompactSpace G] [ConnectedSpace G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace M] [ChartedSpace H M] [MulAction G M]
    {I : ModelWithCorners ℝ F H},
    _root_.GeoEleven.HasAmbientSmoothAtlas I M →
    _root_.GeoEleven.AmbientSmooth (𝓘(ℝ, E).prod I) I (fun p : G × M => p.1 • p.2) →
    ∀ C : Construction I (actionMaps (M := M) G),
    ∃ (A : ChainProjection (E := E) I C) (K : ∀ q, C.full.forms (q + 1) →ₗ[ℝ] C.full.forms q),
      IsAveragingHomotopy C A K

/-- The same homotopy for a smooth action on a boundaryless manifold, with
the usual manifold smoothness hypotheses. -/
def exists_averagingHomotopy_boundarylessType : Prop :=
  ∀ {E F H G M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H] [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [T2Space G] [SecondCountableTopology G] [CompactSpace G] [ConnectedSpace G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace M] [ChartedSpace H M] [MulAction G M]
    {I : ModelWithCorners ℝ F H} [IsManifold I ∞ M] [I.Boundaryless]
    [ContMDiffSMul 𝓘(ℝ, E) I ∞ G M],
    ∀ C : Construction I (actionMaps (M := M) G),
    ∃ (A : ChainProjection (E := E) I C) (K : ∀ q, C.full.forms (q + 1) →ₗ[ℝ] C.full.forms q),
      IsAveragingHomotopy C A K

end Specs.GeoEleven.FormAverageHomotopy

import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.FormAverageHomotopy

open Set MeasureTheory
open scoped ContDiff Manifold

namespace Specs.GeoEleven.InvariantCohomology

open Specs.GeoEleven.DeRhamAlgebra Specs.GeoEleven.FormAverage
open Specs.GeoEleven.FormAverageHomotopy

variable {E F H G M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [Group G] [TopologicalSpace G] [ChartedSpace E G]
  [T2Space G] [CompactSpace G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace M] [ChartedSpace H M] [MulAction G M]
  {I : ModelWithCorners ℝ F H}

/-- The algebra equivalence is the invariant inclusion, with inverse on each
grade represented by the normalized Haar average of a closed form. -/
def IsInducedByAveraging (C : Construction I (actionMaps (M := M) G))
    (A : ChainProjection (E := E) I C) : Prop :=
  letI := C.invariantCohomology.gradedRing
  letI := C.fullCohomology.gradedRing
  letI := C.invariantCohomology.gradedAlgebra
  letI := C.fullCohomology.gradedAlgebra
  ∃ e : DirectSum ℕ C.invariant.Cohomology ≃ₐ[ℝ] DirectSum ℕ C.full.Cohomology,
    e.toAlgHom = C.inclusion.algebraMap ∧
    ∀ q (α : C.full.cycles q),
      ∃ β : C.invariant.cycles q, β.val = A.project q α.val ∧
        e.symm (DirectSum.of C.full.Cohomology q (C.full.classOf α)) =
          DirectSum.of C.invariant.Cohomology q (C.invariant.classOf β)

/-- Invariant de Rham cohomology for a smooth action, including ordinary
boundary charts with smooth local ambient extensions. -/
def exists_invariantCohomologyType : Prop :=
  ∀ {E F H G M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H] [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [T2Space G] [SecondCountableTopology G] [CompactSpace G] [ConnectedSpace G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [SecondCountableTopology M]
    [MulAction G M] {I : ModelWithCorners ℝ F H},
    _root_.GeoEleven.HasAmbientSmoothAtlas I M →
    _root_.GeoEleven.AmbientSmooth (𝓘(ℝ, E).prod I) I (fun p : G × M => p.1 • p.2) →
    ∀ C : Construction I (actionMaps (M := M) G),
    ∃ (A : ChainProjection (E := E) I C) (K : ∀ q, C.full.forms (q + 1) →ₗ[ℝ] C.full.forms q),
      IsAveragingHomotopy C A K ∧ IsInducedByAveraging C A

/-- The graded de Rham algebra isomorphism for the usual boundaryless smoothness
convention. -/
def exists_invariantCohomology_boundarylessType : Prop :=
  ∀ {E F H G M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H] [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [T2Space G] [SecondCountableTopology G] [CompactSpace G] [ConnectedSpace G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [SecondCountableTopology M]
    [MulAction G M] {I : ModelWithCorners ℝ F H} [IsManifold I ∞ M] [I.Boundaryless]
    [ContMDiffSMul 𝓘(ℝ, E) I ∞ G M],
    ∀ C : Construction I (actionMaps (M := M) G),
    ∃ (A : ChainProjection (E := E) I C) (K : ∀ q, C.full.forms (q + 1) →ₗ[ℝ] C.full.forms q),
      IsAveragingHomotopy C A K ∧ IsInducedByAveraging C A

end Specs.GeoEleven.InvariantCohomology

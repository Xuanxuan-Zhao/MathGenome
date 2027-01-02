import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result1_1

noncomputable section
namespace IndexGeometry.TOP08

/- Export the canonical data transparently so later results use the same
complexes, marked structures and coordinate predicates as their Specs. -/
abbrev Complex : Specs.IndexGeometry.TOP08.Structures.ComplexType := @Structures.Complex
abbrev link : Specs.IndexGeometry.TOP08.Structures.linkType := @Structures.link
abbrev closedStar : Specs.IndexGeometry.TOP08.Structures.closedStarType := @Structures.closedStar
abbrev faceSet : Specs.IndexGeometry.TOP08.Structures.faceSetType := @Structures.faceSet
abbrev realization : Specs.IndexGeometry.TOP08.Structures.realizationType := @Structures.realization
abbrev Triangulation : Specs.IndexGeometry.TOP08.Structures.TriangulationType := @Structures.Triangulation
abbrev PLOn : Specs.IndexGeometry.TOP08.Structures.PLOnType := @Structures.PLOn
abbrev PLHomeomorphism : Specs.IndexGeometry.TOP08.Structures.PLHomeomorphismType := @Structures.PLHomeomorphism
abbrev sphereBoundary : Specs.IndexGeometry.TOP08.Structures.sphereBoundaryType := @Structures.sphereBoundary
abbrev SphericalLinks : Specs.IndexGeometry.TOP08.Structures.SphericalLinksType := @Structures.SphericalLinks
abbrev TopologicalAtlas : Specs.IndexGeometry.TOP08.Structures.TopologicalAtlasType := @Structures.TopologicalAtlas
abbrev SmoothAtlas : Specs.IndexGeometry.TOP08.Structures.SmoothAtlasType := @Structures.SmoothAtlas
abbrev PLAtlas : Specs.IndexGeometry.TOP08.Structures.PLAtlasType := @Structures.PLAtlas
abbrev TopManifold : Specs.IndexGeometry.TOP08.Structures.TopManifoldType := @Structures.TopManifold
abbrev PLManifold : Specs.IndexGeometry.TOP08.Structures.PLManifoldType := @Structures.PLManifold
abbrev Marking : Specs.IndexGeometry.TOP08.Structures.MarkingType := @Structures.Marking
abbrev Combinatorial : Specs.IndexGeometry.TOP08.Structures.CombinatorialType := @Structures.Combinatorial
abbrev PLTriangulation : Specs.IndexGeometry.TOP08.Structures.PLTriangulationType := @Structures.PLTriangulation
abbrev SmoothTriangulation : Specs.IndexGeometry.TOP08.Structures.SmoothTriangulationType := @Structures.SmoothTriangulation
abbrev Compatible : Specs.IndexGeometry.TOP08.Structures.CompatibleType := @Structures.Compatible
abbrev MarkedSmoothing : Specs.IndexGeometry.TOP08.Structures.MarkedSmoothingType := @Structures.MarkedSmoothing
abbrev Concordance : Specs.IndexGeometry.TOP08.Structures.ConcordanceType := @Structures.Concordance
abbrev Relative : Specs.IndexGeometry.TOP08.Structures.RelativeType := @Structures.Relative
abbrev PLConcordance : Specs.IndexGeometry.TOP08.Structures.PLConcordanceType := @Structures.PLConcordance
abbrev SmoothingConcordance : Specs.IndexGeometry.TOP08.Structures.SmoothingConcordanceType := @Structures.SmoothingConcordance
abbrev RelativePLConcordance : Specs.IndexGeometry.TOP08.Structures.RelativePLConcordanceType := @Structures.RelativePLConcordance
abbrev RelativeSmoothingConcordance : Specs.IndexGeometry.TOP08.Structures.RelativeSmoothingConcordanceType := @Structures.RelativeSmoothingConcordance

/-- In dimension zero the standard link has no geometric points,
even though the augmented complex retains its empty face. -/
theorem sphereBoundary_zero_realization : realization (sphereBoundary 0) = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨s, hs, h⟩ := Set.mem_iUnion₂.mp hx
  have hempty : s = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro i hi
    apply hs
    apply Finset.eq_univ_of_forall
    intro j
    have e : j = i := by omega
    rwa [e]
  have hsum := h.2.2
  simp [hempty] at hsum

open Classical in
/-- The cone description includes the base as well as every face
containing the apex. -/
theorem mem_closedStar_iff {V : Type} (K : Complex V) (v : V) (hv : {v} ∈ K.faces)
    (s : Finset V) : s ∈ closedStar K v hv ↔ insert v s ∈ K.faces := by
  constructor
  · rintro (h | ⟨t, ht, rfl⟩)
    · exact h.2.2
    · simpa using ht.2.2
  · intro h
    by_cases hs : v ∈ s
    · right
      refine ⟨s.erase v, ⟨K.down h ?_, Finset.notMem_erase _ _, ?_⟩,
        Finset.insert_erase hs⟩
      · exact (Finset.erase_subset _ _).trans (Finset.subset_insert _ _)
      · rw [Finset.insert_erase hs]
        exact K.down h (Finset.subset_insert _ _)
    · exact Or.inl ⟨K.down h (Finset.subset_insert _ _), hs, h⟩

open scoped unitInterval
open SmoothManifolds.ModelData Structures

/-- Every model corner in a smooth concordance lies over an end.
The chart's interval coordinate need not be the source height. -/
theorem corner_over_end {X : Type} [TopologicalSpace X] {n : ℕ}
    {A B : Set (Patch X (Euclidean n))} (C : Concordance .smooth A B)
    (c : OpenPartialHomeomorph (X × I) (CylinderModel n)) (hc : c ∈ C.val.charts)
    (z : X × I) (hz : z ∈ c.source) (hf : (c z).1.val ∈ halfSpaceFace n)
    (he : (c z).2.val = 0 ∨ (c z).2.val = 1) :
    z.2.val = 0 ∨ z.2.val = 1 := by
  rcases z.2.property.1.eq_or_lt with h | h
  · exact Or.inl h.symm
  rcases z.2.property.2.eq_or_lt with k | k
  · exact Or.inr k
  obtain ⟨lo, hi⟩ := C.property.1.2 c hc z hz h k hf
  exact (he.elim lo.ne' hi.ne).elim

end IndexGeometry.TOP08

import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Localization.Partitions

namespace Top03.DeRham

open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.PartitionData

universe u

/-- A smooth cutoff about a compact set in a boundaryless manifold. -/
theorem exists_smooth_cutoff {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M) (K : Set M) (hK : IsCompact K) :
    ∃ χ : M → ℝ, ScalarSmooth S.smoothStructure.val χ ∧
      (∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) ∧ IsCompact (sectionSupport χ) ∧
      ∃ V : Set M, IsOpen V ∧ K ⊆ V ∧ Set.EqOn χ (fun _ => 1) V := by
  obtain ⟨χ, ⟨hSmooth, hRange, hOne, _⟩, hSupport⟩ :=
    SmoothManifolds.exists_compactly_supported_smooth_cutoff S K Set.univ
      hK isOpen_univ (Set.subset_univ K)
  exact ⟨χ, hSmooth, hRange, hSupport, hOne⟩

end Top03.DeRham

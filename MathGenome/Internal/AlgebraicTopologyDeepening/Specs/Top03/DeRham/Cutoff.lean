import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Localization.Partitions

namespace Specs.Top03.DeRham

open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.PartitionData

universe u

/-- Lemma 3.1. A compact set admits a smooth cutoff that is one on an open
neighborhood of the entire set and has compact closed support. -/
def exists_smooth_cutoffType :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M) (K : Set M), IsCompact K →
    ∃ χ : M → ℝ, ScalarSmooth S.smoothStructure.val χ ∧
      (∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) ∧ IsCompact (sectionSupport χ) ∧
      ∃ V : Set M, IsOpen V ∧ K ⊆ V ∧ Set.EqOn χ (fun _ => 1) V

end Specs.Top03.DeRham

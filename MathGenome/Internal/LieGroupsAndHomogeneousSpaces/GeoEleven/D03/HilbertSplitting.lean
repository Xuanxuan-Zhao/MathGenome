import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.LieGroups
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.ComplexActions
import MathGenome.Internal.HarmonicAnalysis01.AN06.Groups.CompactRepresentationDecomposition
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.HilbertSplitting

open scoped ContDiff Manifold

namespace GeoEleven.D03

open AN06.Groups

universe e g v

/-- The arbitrary-Hilbert-space decomposition in Result D03.02. -/
theorem hilbertSplitting :
    Specs.GeoEleven.D03.HilbertSplitting.hilbertSplitting.{e, g, v} := by
  intro E G V _ _ _ _ _ _ _ _ _ _ _ _ hG ρ
  change RealLieGroup E G at hG
  let : LieGroup 𝓘(ℝ, E) ∞ G := hG.2
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  obtain ⟨S, hS, hOrthogonal, hDense⟩ :=
    CompactRepresentationDecomposition.decomposition ρ
  have hInvariant (W : S) : ρ.IsInvariant W.val := by
    obtain ⟨_, σ, _, hσ⟩ := hS W
    intro x w hw
    change ρ x w ∈ W.val
    have h := hσ x ⟨w, hw⟩
    change (σ x ⟨w, hw⟩ : V) = ρ x w at h
    rw [← h]
    exact (σ x ⟨w, hw⟩).property
  have hIrreducible (W : S) :
      (subrepresentation ρ W.val (hInvariant W)).IsIrreducible := by
    obtain ⟨_, σ, hσ, hIntertwines⟩ := hS W
    have hAction : (fun x w => subrepresentation ρ W.val (hInvariant W) x w) =
        (fun x w => σ x w) := by
      funext x w
      apply Subtype.ext
      exact (subrepresentation_apply ρ W.val (hInvariant W) x w).trans
        (hIntertwines x w).symm
    change IsIrreducible (fun x w => subrepresentation ρ W.val (hInvariant W) x w)
    rw [hAction]
    exact hσ
  exact ⟨⟨S, fun W => (hS W).1, hInvariant, hIrreducible, hOrthogonal, hDense⟩⟩

end GeoEleven.D03

import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.G1_1

open Set
open scoped Topology
universe u

namespace PC2D1.TOP01

variable (X : Type u) [TopologicalSpace X]

theorem compactSpace_iff_ultrafilter_convergence :
    CompactSpace X ↔ ∀ U : Ultrafilter X, ∃ x : X, U.toFilter ≤ 𝓝 x := by
  rw [← isCompact_univ_iff, isCompact_iff_ultrafilter_le_nhds]
  simp

theorem compactSpace_iff_ultraFamily_convergence :
    CompactSpace X ↔ ∀ A : Set (Set X), ultraFamily A → ∃ x : X, converges A x := by
  rw [compactSpace_iff_ultrafilter_convergence]
  constructor
  · intro h A hA
    obtain ⟨U, rfl, _⟩ := (ultraFamily_iff_ultrafilter A).mp hA
    obtain ⟨x, hx⟩ := h U
    exact ⟨x, (converges_iff_le _ x).mpr hx⟩
  · intro h U
    have hU : ultraFamily U.toFilter.sets :=
      (ultraFamily_sets _).mpr ((isUltrafilter_iff_bundled _).mpr ⟨U, rfl⟩)
    obtain ⟨x, hx⟩ := h _ hU
    exact ⟨x, (converges_iff_le _ x).mp hx⟩

theorem compactSpace_iff_closed_fip :
    CompactSpace X ↔
      ∀ A : Set (Set X), (∀ F ∈ A, IsClosed F) → hasFIP A → (⋂₀ A).Nonempty :=
  (D10Topology.Ch05.coverCompact_iff_compactSpace X).symm.trans
    (D10Topology.Ch05.coverCompact_iff_closed_fip X)

end PC2D1.TOP01

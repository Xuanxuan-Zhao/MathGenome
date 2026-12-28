import Mathlib.Basic.Real.Embedding

namespace JointFoundations.FND07

theorem exists_normalized_embedding {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] [Nontrivial G]
    (h : ∀ x y : G, 0 < x → 0 < y → ∃ n : ℤ, 1 ≤ n ∧ y ≤ n • x)
    (u : G) (hu : 0 < u) :
    ∃ r : G →+o ℝ, Function.Injective r ∧ (∀ x y, r x ≤ r y ↔ x ≤ y) ∧ r u = 1 := by
  let : Archimedean G := by
    constructor
    intro y x hx
    rcases le_or_gt y 0 with hy | hy
    · exact ⟨0, by simpa using hy⟩
    obtain ⟨n, hn, hbound⟩ := h x y hx hy
    refine ⟨n.toNat, ?_⟩
    rw [← natCast_zsmul, Int.toNat_of_nonneg (le_trans zero_le_one hn)]
    exact hbound
  let : One G := ⟨u⟩
  let : ZeroLEOneClass G := ⟨hu.le⟩
  let : NeZero (1 : G) := ⟨hu.ne'⟩
  exact ⟨Archimedean.embedReal G, Archimedean.embedReal_injective G,
    fun _ _ => (Archimedean.embedRealFun_strictMono G).le_iff_le,
    Archimedean.embedReal_one (M := G)⟩

end JointFoundations.FND07

import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.CutOrder

namespace JointFoundations.FND01.CutOrder

theorem cutInclusionLinear : IsLinearOrder D cutLE where
  refl A := le_refl A
  trans _ _ _ h k := le_trans h k
  antisymm _ _ h k := le_antisymm h k
  total A B := by
    by_cases h : ∃ a ∈ A.val, a ∉ B.val
    · obtain ⟨a, ha, hn⟩ := h
      right
      intro b hb
      rcases le_total b a with hba | hab
      · exact A.property.2.2.1 hba ha
      · exact (hn (B.property.2.2.1 hab hb)).elim
    · left
      intro a ha
      exact Classical.byContradiction fun hn => h ⟨a, ha, hn⟩

theorem cutUnionLUB (S : Set D) (hne : S.Nonempty) (hb : BddAbove S) :
    ∃ U : D, U.val = {q : ℚ | ∃ A ∈ S, q ∈ A.val} ∧ IsLUB S U := by
  let T : Set ℚ := {q | ∃ A ∈ S, q ∈ A.val}
  have below : ∀ B ∈ upperBounds S, T ⊆ B.val := by
    rintro B hB q ⟨A, hA, hq⟩
    exact (show A.val ⊆ B.val from hB hA) hq
  have hT : IsRatCut T := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · obtain ⟨A, hA⟩ := hne
      obtain ⟨q, hq⟩ := A.property.1
      exact ⟨q, A, hA, hq⟩
    · obtain ⟨B, hB⟩ := hb
      obtain ⟨r, hr⟩ := B.property.2.1
      exact ⟨r, fun h => hr (below B hB h)⟩
    · rintro a b hab ⟨A, hA, hq⟩
      exact ⟨A, hA, A.property.2.2.1 hab hq⟩
    · rintro a ⟨A, hA, ha⟩
      obtain ⟨b, hb', hab⟩ := A.property.2.2.2 a ha
      exact ⟨b, ⟨A, hA, hb'⟩, hab⟩
  refine ⟨⟨T, hT⟩, rfl, ?_, ?_⟩
  · intro A hA q hq
    exact ⟨A, hA, hq⟩
  · intro B hB
    exact below B hB

end JointFoundations.FND01.CutOrder

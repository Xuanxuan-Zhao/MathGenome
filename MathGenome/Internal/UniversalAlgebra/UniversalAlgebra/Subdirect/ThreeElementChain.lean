import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Subdirect.Coordinates
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Subdirect.ThreeElementChainMaps
import Mathlib.Tactic.FinCases

namespace UniversalAlgebra.ThreeElementChain

open NonpermutableLattice

theorem productMap_values :
    productMap 0 = ![0, 0] ∧
      productMap 1 = ![0, 1] ∧
      productMap 2 = ![1, 1] := by
  refine ⟨?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;> rfl

theorem productMap_isSubdirectEmbedding : productMap.IsSubdirectEmbedding := by
  refine ⟨?_, ?_⟩
  · have separates : ∀ a b : Fin 3,
        productMap a 0 = productMap b 0 → productMap a 1 = productMap b 1 → a = b := by
      decide
    exact fun a b h => separates a b (congrFun h 0) (congrFun h 1)
  · intro i
    unfold productMap
    rw [Hom.piProj_comp_piLift]
    fin_cases i
    · exact lowerCollapse_surjective
    · exact upperCollapse_surjective

/-- The induced isomorphism is the corestriction to the three displayed points. -/
theorem image_representation :
    Set.range productMap = {![0, 0], ![0, 1], ![1, 1]} ∧
      productMap.rangeSubalgebra.IsSubdirectProduct ∧
      ∃ e : AlgIso (latticeAlgebra (Fin 3)) productMap.rangeAlgebra,
        e.toHom = productMap.toRange := by
  refine ⟨?_, productMap.subdirectRange productMap_isSubdirectEmbedding⟩
  obtain ⟨h₀, h₁, h₂⟩ := productMap_values
  ext y
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, rfl⟩
    fin_cases x
    · exact Or.inl h₀
    · exact Or.inr (Or.inl h₁)
    · exact Or.inr (Or.inr h₂)
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, h₀⟩
    · exact ⟨1, h₁⟩
    · exact ⟨2, h₂⟩

end UniversalAlgebra.ThreeElementChain

import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.BaireAlgebra

namespace PC2D1.FND06

open scoped symmDiff
universe u

theorem meagre_iff_countable_union {X : Type u} [TopologicalSpace X] (s : Set X) :
    IsMeagre s ↔ ∃ S : Set (Set X), (∀ t ∈ S, IsNowhereDense t) ∧ S.Countable ∧ s = ⋃₀ S :=
  isMeagre_iff_eq_countable_union_isNowhereDense

/-- Mathlib's open approximation uses equality on a residual set.
Its exceptional set is precisely the symmetric difference. -/
theorem baire_iff_open_symmDiff {X : Type u} [TopologicalSpace X] (s : Set X) :
    BaireMeasurableSet s ↔ ∃ U : Set X, IsOpen U ∧ IsMeagre (s ∆ U) := by
  rw [BaireMeasurableSet.iff_residualEq_isOpen]
  refine exists_congr fun U => and_congr_right fun _ => ?_
  rw [Filter.eventuallyEqSet_iff, IsMeagre]
  have he : (s ∆ U)ᶜ = {x | x ∈ s ↔ x ∈ U} := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_symmDiff, Set.mem_setOf_eq]
    tauto
  rw [he]
  rfl

theorem baire_sigma_algebra (X : Type u) [TopologicalSpace X] :
    ∃ m : MeasurableSpace X, borel X ≤ m ∧
      ∀ s : Set X, @MeasurableSet X m s ↔ BaireMeasurableSet s :=
  ⟨eventuallyMeasurableSpace (borel X) (residual X), le_eventuallyMeasurableSpace,
    fun _ => Iff.rfl⟩

end PC2D1.FND06

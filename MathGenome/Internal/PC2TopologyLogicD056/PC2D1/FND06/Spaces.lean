import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Spaces

namespace PC2D1.FND06.Spaces
open TopologicalSpace
universe u v

namespace Realization
abbrev sectionAt := @PC2D1.FND06.Spaces.sectionAt.{u,v}
abbrev dom := @PC2D1.FND06.Spaces.dom.{u,v}
abbrev IsUniformization := @PC2D1.FND06.Spaces.IsUniformization.{u,v}
end Realization

theorem polish_iff (X : Type u) [TopologicalSpace X] :
    PolishSpace X ↔ SeparableSpace X ∧ IsCompletelyMetrizableSpace X := by
  constructor
  · intro h
    exact ⟨inferInstance, inferInstance⟩
  · rintro ⟨hs, hc⟩
    infer_instance

theorem standardBorel_iff (X : Type u) [m : MeasurableSpace X] :
    StandardBorelSpace X ↔ ∃ t : TopologicalSpace X, @PolishSpace X t ∧ m = @borel X t := by
  constructor
  · intro h
    obtain ⟨t, hb, hp⟩ := h.polish
    exact ⟨t, hp, hb.measurable_eq⟩
  · rintro ⟨t, hp, he⟩
    exact ⟨t, ⟨he⟩, hp⟩

theorem zeroDimensional_iff (X : Type u) [TopologicalSpace X] :
    ZeroDimensionalSpace X ↔ IsTopologicalBasis {s : Set X | IsClopen s} :=
  zeroDimensionalSpace_iff_isTopologicalBasis_isClopen

theorem measurableSet_trace_iff {X : Type u} [MeasurableSpace X] (D : Set X) (s : Set D) :
    MeasurableSet s ↔ ∃ t : Set X, MeasurableSet t ∧ Subtype.val ⁻¹' t = s :=
  Iff.rfl

theorem uniformization_iff {X : Type u} {Y : Type v} (P G : Set (X × Y)) :
    IsUniformization P G ↔ G ⊆ P ∧ dom G = dom P ∧
      ∀ x y z, (x, y) ∈ G → (x, z) ∈ G → y = z := by
  constructor
  · rintro ⟨hsub, h⟩
    refine ⟨hsub, Set.Subset.antisymm ?_ ?_, ?_⟩
    · rintro x ⟨y, hy⟩
      exact ⟨y, hsub hy⟩
    · intro x hx
      exact (h x hx).exists
    · intro x y z hy hz
      exact (h x ⟨y, hsub hy⟩).unique hy hz
  · rintro ⟨hsub, he, hu⟩
    refine ⟨hsub, fun x hx => ?_⟩
    rw [← he] at hx
    obtain ⟨y, hy⟩ := hx
    exact ⟨y, hy, fun z hz => hu x z y hz hy⟩

end PC2D1.FND06.Spaces

import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.Families

open scoped Uniformity
noncomputable section
universe u v

namespace PC2D1.TOP01.Families

-- Reuse the shared objects so downstream Specs and proofs agree by reduction.
abbrev IsKSpace := @PC2D1.TOP01.IsKSpace
abbrev relBall := @PC2D1.TOP01.relBall
abbrev relImage := @PC2D1.TOP01.relImage
abbrev relComp := @PC2D1.TOP01.relComp
abbrev EqOnCompacts := @PC2D1.TOP01.EqOnCompacts
abbrev J := @PC2D1.TOP01.J
abbrev pointwiseTopology := @PC2D1.TOP01.pointwiseTopology
abbrev productClosure := @PC2D1.TOP01.productClosure
abbrev pointwiseClosure := @PC2D1.TOP01.pointwiseClosure
abbrev compactOpenClosure := @PC2D1.TOP01.compactOpenClosure

/-- A single relatively open neighborhood works for all members of the family. -/
theorem eqOnCompacts_iff {X : Type u} [TopologicalSpace X] {Y : Type v} [UniformSpace Y] (A : Set (X → Y)) :
    EqOnCompacts A ↔
    ∀ K : Set X, IsCompact K → ∀ x ∈ K, ∀ E ∈ 𝓤 Y,
      ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ t ∈ U ∩ K, ∀ h ∈ A, (h x, h t) ∈ E := by
  constructor
  · intro h K hK x hx E hE
    obtain ⟨U, ho, hu, hall⟩ := mem_nhdsWithin.mp (h K hK x hx E hE)
    exact ⟨U, ho, hu, fun _ ht g hg => hall ht ⟨g, hg⟩⟩
  · intro h K hK x hx E hE
    obtain ⟨U, ho, hu, hall⟩ := h K hK x hx E hE
    exact mem_nhdsWithin.mpr ⟨U, ho, hu, fun t ht g => hall t ht g.val g.property⟩

end PC2D1.TOP01.Families

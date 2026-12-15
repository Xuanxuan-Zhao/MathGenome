import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HClosedQuotient
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Metrizable.Urysohn

open Set Topology TopologicalSpace

namespace Geo05

universe u v

private theorem secondCountable_of_closedMap
    {P : Type u} {Q : Type v} [TopologicalSpace P] [TopologicalSpace Q]
    [SecondCountableTopology P] {π : P → Q} (hπ : IsQuotientMap π)
    (hclosed : IsClosedMap π) (hfiber : ∀ q, IsCompact (π ⁻¹' {q})) :
    SecondCountableTopology Q := by
  obtain ⟨B, hBcount, _, hB⟩ := exists_countable_basis P
  let V (F : Set (Set P)) : Set Q := (π '' (⋃ U ∈ F, U)ᶜ)ᶜ
  let finiteFamilies := {F : Set (Set P) | F.Finite ∧ F ⊆ B}
  have hV (F : Set (Set P)) (q : Q) : q ∈ V F ↔ π ⁻¹' {q} ⊆ ⋃ U ∈ F, U := by
    change q ∉ π '' (⋃ U ∈ F, U)ᶜ ↔ _
    constructor
    · intro h x hx
      by_contra hx'
      exact h ⟨x, hx', hx⟩
    · rintro h ⟨x, hx, rfl⟩
      exact hx (h rfl)
  have hBasis : IsTopologicalBasis (V '' finiteFamilies) := by
    apply isTopologicalBasis_of_isOpen_of_nhds
    · rintro _ ⟨F, hF, rfl⟩
      have hOpen : IsOpen (⋃ U ∈ F, U) :=
        isOpen_biUnion fun U hU ↦ hB.isOpen (hF.2 hU)
      exact (hclosed _ hOpen.isClosed_compl).isOpen_compl
    · intro q W hq hW
      let C := {U ∈ B | U ⊆ π ⁻¹' W}
      have hCover : π ⁻¹' {q} ⊆ ⋃ U ∈ C, U := by
        intro x hx
        have hxW : x ∈ π ⁻¹' W := by
          have hxq : π x = q := hx
          change π x ∈ W
          rw [hxq]
          exact hq
        obtain ⟨U, hUB, hxU, hUW⟩ :=
          hB.exists_subset_of_mem_open hxW (hW.preimage hπ.continuous)
        exact mem_iUnion₂.mpr ⟨U, ⟨hUB, hUW⟩, hxU⟩
      obtain ⟨F, hFC, hFfin, hFcover⟩ :=
        (hfiber q).elim_finite_subcover_image (c := id)
          (fun U hU ↦ hB.isOpen hU.1) hCover
      refine ⟨V F, ⟨F, ⟨hFfin, fun U hU ↦ (hFC hU).1⟩, rfl⟩,
        (hV F q).2 hFcover, ?_⟩
      intro y hy
      obtain ⟨x, rfl⟩ := hπ.surjective y
      obtain ⟨U, hUF, hxU⟩ := mem_iUnion₂.mp ((hV F (π x)).1 hy (mem_singleton _))
      exact (hFC hUF).2 hxU
  exact hBasis.secondCountableTopology ((countable_ofPred_finite_subset hBcount).image V)

/-- A compact metrizable space has compact, Hausdorff, metrizable quotients
whenever the fiber relation is closed. -/
theorem closedQuotient
    {P : Type u} {Q : Type v} [TopologicalSpace P] [TopologicalSpace Q]
    [CompactSpace P] [MetrizableSpace P] (π : P → Q) (hπ : IsQuotientMap π)
    (hrel : IsClosed {p : P × P | π p.1 = π p.2}) :
    CompactSpace Q ∧ T2Space Q ∧ MetrizableSpace Q := by
  have hclosed : IsClosedMap π := by
    intro C hC
    apply hπ.isCoinducing.isClosed_preimage.mp
    have hSat : π ⁻¹' (π '' C) =
        Prod.fst '' ({p : P × P | π p.1 = π p.2} ∩ Prod.snd ⁻¹' C) := by
      ext x
      constructor
      · rintro ⟨y, hy, hyx⟩
        exact ⟨(x, y), ⟨hyx.symm, hy⟩, rfl⟩
      · rintro ⟨⟨x', y⟩, ⟨hxy, hy⟩, rfl⟩
        exact ⟨y, hy, hxy.symm⟩
    rw [hSat]
    exact isClosedMap_fst_of_compactSpace _ (hrel.inter (hC.preimage continuous_snd))
  have hfiber (q : Q) : IsCompact (π ⁻¹' {q}) := by
    obtain ⟨x, rfl⟩ := hπ.surjective q
    exact (hrel.preimage (continuous_id.prodMk continuous_const :
      Continuous fun y : P ↦ (y, x))).isCompact
  have hproper := isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨hπ.continuous, hclosed, hfiber⟩
  let _ : CompactSpace Q := hπ.surjective.compactSpace hπ.continuous
  let _ : T2Space Q := by
    apply t2_iff_isClosed_diagonal.mpr
    have hdiag : Prod.map π π '' {p : P × P | π p.1 = π p.2} = diagonal Q := by
      change Prod.map π π '' (Prod.map π π ⁻¹' diagonal Q) = diagonal Q
      exact (hπ.surjective.prodMap hπ.surjective).image_preimage _
    rw [← hdiag]
    exact (hproper.prodMap hproper).isClosedMap _ hrel
  let _ : SecondCountableTopology Q := secondCountable_of_closedMap hπ hclosed hfiber
  exact ⟨inferInstance, inferInstance, metrizableSpace_of_t3_secondCountable Q⟩

end Geo05

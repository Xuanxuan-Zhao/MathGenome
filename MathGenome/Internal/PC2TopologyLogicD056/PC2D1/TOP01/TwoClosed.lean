import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.TwoClosed
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.AlongClosed

namespace PC2D1.TOP01.TwoClosed
open TopologicalSpace Covers DimValue
universe u

theorem dim_le_of_two_closed {X : Type u} [TopologicalSpace X] [MetrizableSpace X]
    [CompactSpace X] (F G : Set X) (hF : IsClosed F) (hG : IsClosed G)
    (hFG : F ∪ G = Set.univ) (n : ℕ)
    (dF : letI : CompactSpace F := isCompact_iff_compactSpace.mp hF.isCompact
          Dim F ≤ ((n : ℤ) : WithTop ℤ))
    (dG : letI : CompactSpace G := isCompact_iff_compactSpace.mp hG.isCompact
          Dim G ≤ ((n : ℤ) : WithTop ℤ)) :
    Dim X ≤ ((n : ℤ) : WithTop ℤ) := by
  classical
  apply (DimTest.dim_le_iff X n).mpr
  intro k A hA
  obtain ⟨m, B, hB, hBA, boundF⟩ := AlongClosed.refineAlongClosed F hF n dF
    (fun i => (A i : Set X)) ⟨hA, fun i => (A i).isOpen⟩
  obtain ⟨l, C, hC, hCB, boundG⟩ := AlongClosed.refineAlongClosed G hG n dG B hB
  let b := fun j => (hCB j).choose
  let D : Fin m → Opens X := fun i =>
    ⟨⋃ j, ⋃ (_ : b j = i), C j, isOpen_iUnion fun j => isOpen_iUnion fun _ => hC.2 j⟩
  have mem (x : X) (i : Fin m) : x ∈ D i ↔ ∃ j, b j = i ∧ x ∈ C j := by
    change x ∈ (⋃ j, ⋃ (_ : b j = i), C j) ↔ _
    simp only [Set.mem_iUnion, exists_prop]
  have sub (i : Fin m) : (D i : Set X) ⊆ B i := by
    intro x hx
    obtain ⟨j, rfl, hj⟩ := (mem x i).mp hx
    exact (hCB j).choose_spec hj
  refine ⟨m, D, ?_, ?_, (orderLE_iff_multiplicity X D _).mp ?_⟩
  · intro x
    obtain ⟨j, hj⟩ := hC.1 x
    exact ⟨b j, (mem x _).mpr ⟨j, rfl, hj⟩⟩
  · intro i
    obtain ⟨a, ha⟩ := hBA i
    exact ⟨a, Set.Subset.trans (sub i) ha⟩
  · intro x s hs
    have hx : x ∈ F ∪ G := hFG.symm ▸ Set.mem_univ x
    rcases hx with hf | hg
    · exact boundF ⟨x, hf⟩ s fun i hi => sub i (hs i hi)
    · -- Each active group is the image of an active C-index.
      let t := Finset.univ.filter fun j => x ∈ C j
      have incl : s ⊆ t.image b := by
        intro i hi
        obtain ⟨j, hj, hc⟩ := (mem x i).mp (hs i hi)
        exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, hj⟩
      exact (Finset.card_le_card incl).trans (Finset.card_image_le.trans
        (boundG ⟨x, hg⟩ t fun j hj => (Finset.mem_filter.mp hj).2))

end PC2D1.TOP01.TwoClosed

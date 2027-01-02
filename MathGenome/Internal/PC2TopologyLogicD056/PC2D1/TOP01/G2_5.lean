import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.G2_5
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.DimTest
import Mathlib.Data.Finset.Max

namespace PC2D1.TOP01.G2_5
open TopologicalSpace DimValue Covers Set
universe u
variable {X : Type u} [TopologicalSpace X]

private theorem clopen_of_order_one {m : ℕ} {V : Fin m → Set X}
    (hV : OpenCover V) (ho : OrderLE V 1) (j : Fin m) : IsClopen (V j) := by
  classical
  refine ⟨isOpen_compl_iff.mp ?_, hV.2 j⟩
  have he : (V j)ᶜ = ⋃ i, ⋃ (_ : i ≠ j), V i := by
    ext y
    simp only [mem_compl_iff, mem_iUnion]
    constructor
    · intro hn
      obtain ⟨i, hi⟩ := hV.1 y
      exact ⟨i, fun e => hn (e ▸ hi), hi⟩
    · rintro ⟨i, hij, hi⟩ hj
      have h := Finset.card_le_one.mp ((orderLE_iff_card V 1).mp ho y)
      exact hij (h i (by simpa using hi) j (by simpa using hj))
  rw [he]
  exact isOpen_iUnion fun i => isOpen_iUnion fun _ => hV.2 i

private theorem disjoint_refinement {m : ℕ} (V : Fin m → Set X)
    (hc : IsCover V) (hv : ∀ i, IsClopen (V i)) :
    ∃ W : Fin m → Set X, OpenCover W ∧ (∀ i, W i ⊆ V i) ∧ OrderLE W 1 := by
  classical
  let W := fun i => V i \ ⋃ j ∈ Iio i, V j
  have earlier {x : X} {i j : Fin m} (hi : x ∈ W i) (hj : x ∈ V j) : i ≤ j :=
    le_of_not_gt fun lt => hi.2 (mem_iUnion₂.mpr ⟨j, lt, hj⟩)
  refine ⟨W, ⟨?_, ?_⟩, fun i => diff_subset, ?_⟩
  · intro x
    let s := Finset.univ.filter fun i => x ∈ V i
    obtain ⟨i, hi⟩ := hc x
    have hs : s.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    refine ⟨s.min' hs, (Finset.mem_filter.mp (s.min'_mem hs)).2, ?_⟩
    intro hx
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hx
    exact (not_lt_of_ge (s.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxj⟩))) hj
  · intro i
    exact ((hv i).diff ((Set.toFinite (Iio i)).isClopen_biUnion fun j _ => hv j)).2
  · intro x s hs
    exact Finset.card_le_one.mpr fun i hi j hj =>
      le_antisymm (earlier (hs i hi) (hs j hj).1) (earlier (hs j hj) (hs i hi).1)

theorem dimLE_zero_iff_clopen_basis (X : Type u) [TopologicalSpace X]
    [MetrizableSpace X] [CompactSpace X] :
    DimLE X 0 ↔ IsTopologicalBasis {s : Set X | IsClopen s} := by
  classical
  rw [DimTest.dimLE_iff_finite_refinements.{u,0} X 0]
  constructor
  · intro h
    refine isTopologicalBasis_of_isOpen_of_nhds (fun _ hs => IsClopen.isOpen hs) ?_
    intro x U hx hu
    let A : Bool → Set X := fun b => if b then U else {x}ᶜ
    have ha : OpenCover A := by
      constructor
      · intro y
        by_cases e : y = x
        · exact ⟨true, e.symm ▸ hx⟩
        · exact ⟨false, e⟩
      · intro b
        cases b
        · exact isClosed_singleton.isOpen_compl
        · exact hu
    obtain ⟨m, V, hv, hr, ho⟩ := h Bool A ha
    obtain ⟨j, hj⟩ := hv.1 x
    refine ⟨V j, clopen_of_order_one hv ho j, hj, ?_⟩
    obtain ⟨b, hb⟩ := hr j
    cases b
    · exact False.elim (hb hj rfl)
    · exact hb
  · intro h ι U hu
    have localCover : ∀ x : X, ∃ S : Set X, IsClopen S ∧ x ∈ S ∧ ∃ i, S ⊆ U i := by
      intro x
      obtain ⟨i, hi⟩ := hu.1 x
      obtain ⟨S, hs, hx, hsub⟩ := h.isOpen_iff.mp (hu.2 i) x hi
      exact ⟨S, hs, hx, i, hsub⟩
    choose B hB using localCover
    obtain ⟨t, ht⟩ := finite_subcover isCompact_univ B
      ⟨fun x => ⟨x, (hB x).2.1⟩, fun x => (hB x).1.2⟩
    let e := (Fintype.equivFin ↥t).symm
    let V := fun i => B (e i).val
    have hc : IsCover V := by
      intro x
      obtain ⟨y, hy, hxy⟩ := ht x
      obtain ⟨i, hi⟩ := e.surjective ⟨y, hy⟩
      exact ⟨i, by simpa [V, hi] using hxy⟩
    obtain ⟨W, hw, hs, ho⟩ := disjoint_refinement V hc fun i => (hB (e i)).1
    refine ⟨_, W, hw, ?_, ho⟩
    intro j
    obtain ⟨i, hi⟩ := (hB (e j)).2.2
    exact ⟨i, (hs j).trans hi⟩

end PC2D1.TOP01.G2_5

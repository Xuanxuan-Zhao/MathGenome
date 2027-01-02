import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.BaireGroup
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.BaireAlgebra
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Order.Zorn

namespace PC2D1.FND06
open Set
universe u
variable {X : Type u} [TopologicalSpace X]

private theorem pieces {U : Set X} (h : IsMeagre U) :
    ∃ f : ℕ → Set X, (∀ n, IsNowhereDense (f n)) ∧ U = ⋃ n, f n := by
  obtain ⟨S, hd, hc, rfl⟩ := (meagre_iff_countable_union U).mp h
  obtain ⟨f, hf⟩ := (hc.insert ∅).exists_eq_range (insert_nonempty ∅ S)
  refine ⟨f, fun n => ?_, ?_⟩
  · have hn : f n ∈ insert ∅ S := hf.symm ▸ mem_range_self n
    rcases hn with he | hs
    · rw [he]
      exact isNowhereDense_empty
    · exact hd _ hs
  · rw [← sUnion_range, ← hf, sUnion_insert, empty_union]

/-- At each index, restriction to one open member deletes all the other pieces. -/
theorem isMeagre_sUnion_disjoint_open (S : Set (Set X))
    (hd : S.PairwiseDisjoint id) (h : ∀ U ∈ S, IsOpen U ∧ IsMeagre U) :
    IsMeagre (⋃₀ S) := by
  choose f hf he using fun U : S => pieces (h U U.property).2
  have sub (U : S) (n : ℕ) : f U n ⊆ U.val :=
    (subset_iUnion (f U) n).trans (he U).symm.subset
  have eq : ⋃₀ S = ⋃ n, ⋃ U : S, f U n := by
    rw [iUnion_comm]
    simp_rw [← he]
    ext x
    simp [mem_sUnion]
  rw [eq]
  apply isMeagre_iUnion
  intro n
  apply IsNowhereDense.isMeagre
  rw [isNowhereDense_iff_disjoint, Set.disjoint_left]
  intro x hx hi
  obtain ⟨U, hx⟩ := mem_iUnion.mp hx
  have ho := (h U U.property).1
  have localSub : U.val ∩ (⋃ V : S, f V n) ⊆ f U n := by
    rintro y ⟨hy, hy'⟩
    obtain ⟨V, hv⟩ := mem_iUnion.mp hy'
    have huv : U = V := Subtype.ext (hd.elim U.property V.property
      (fun d => Set.disjoint_left.mp d hy (sub V n hv)))
    exact huv.symm ▸ hv
  have hx' : x ∈ interior (closure (f U n)) :=
    interior_maximal
      ((inter_subset_inter_right _ interior_subset).trans
        (ho.inter_closure.trans (closure_mono localSub)))
      (ho.inter isOpen_interior) ⟨sub U n hx, hi⟩
  exact Set.disjoint_left.mp (isNowhereDense_iff_disjoint.mp (hf U n)) hx hx'

private theorem meagre_of_local
    (h : ∀ x : X, ∃ V : Set X, x ∈ V ∧ IsOpen V ∧ IsMeagre V) :
    IsMeagre (univ : Set X) := by
  let F : Set (Set (Set X)) :=
    {S | S.PairwiseDisjoint id ∧ ∀ V ∈ S, IsOpen V ∧ IsMeagre V}
  have bound : ∀ c ⊆ F, IsChain (· ⊆ ·) c → ∃ B ∈ F, ∀ s ∈ c, s ⊆ B := by
    intro c hc hchain
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun _ hs => subset_sUnion_of_mem hs⟩
    · intro U hu V hv hne
      obtain ⟨s, hs, hus⟩ := mem_sUnion.mp hu
      obtain ⟨t, ht, hvt⟩ := mem_sUnion.mp hv
      obtain ⟨r, hr, hsr, htr⟩ := hchain.directedOn s hs t ht
      exact (hc hr).1 (hsr hus) (htr hvt) hne
    · intro U hu
      obtain ⟨s, hs, hus⟩ := mem_sUnion.mp hu
      exact (hc hs).2 U hus
  obtain ⟨S, hS⟩ := zorn_subset F bound
  obtain ⟨hd, ho⟩ := hS.prop
  have dense : Dense (⋃₀ S) := by
    rw [dense_iff_inter_open]
    rintro W hw ⟨x, hx⟩
    obtain ⟨V, hxv, hv, hm⟩ := h x
    by_contra hn
    have ins : insert (W ∩ V) S ∈ F := by
      refine ⟨pairwiseDisjoint_insert.mpr ⟨hd, ?_⟩, ?_⟩
      · intro T ht _
        exact Set.disjoint_left.mpr fun y hy hyt =>
          hn ⟨y, hy.1, mem_sUnion.mpr ⟨T, ht, hyt⟩⟩
      · rintro T (rfl | ht)
        · exact ⟨hw.inter hv, hm.mono inter_subset_right⟩
        · exact ho T ht
    have hin : W ∩ V ∈ S := hS.2 ins (subset_insert _ _) (mem_insert _ _)
    exact hn ⟨x, hx, mem_sUnion.mpr ⟨_, hin, hx, hxv⟩⟩
  have hcomp := (isClosed_compl_and_isNowhereDense_compl.mpr
    ⟨isOpen_sUnion fun V hv => (ho V hv).1, dense⟩).2
  simpa using (isMeagre_sUnion_disjoint_open S hd ho).union hcomp.isMeagre

theorem not_isMeagre_open_of_nonmeagre {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {A : Set G} (hA : ¬ IsMeagre A)
    {U : Set G} (ho : IsOpen U) (hne : U.Nonempty) : ¬ IsMeagre U := by
  intro hm
  obtain ⟨u, hu⟩ := hne
  apply hA
  refine IsMeagre.mono (subset_univ A) (meagre_of_local fun x => ?_)
  let e := Homeomorph.mulLeft (u * x⁻¹)
  refine ⟨e ⁻¹' U, ?_, ho.preimage e.continuous,
    hm.preimage_of_isOpenMap e.continuous e.isOpenMap⟩
  change u * x⁻¹ * x ∈ U
  simpa [mul_assoc] using hu

end PC2D1.FND06

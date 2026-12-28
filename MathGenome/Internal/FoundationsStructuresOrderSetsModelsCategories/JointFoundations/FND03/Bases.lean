import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Acl
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Bases
import Mathlib.Order.TeichmullerTukey

open Set Cardinal

namespace JointFoundations.FND03.IsPregeometryOn

variable {α : Type*} {D : Set α} {cl : Set α → Set α} (h : IsPregeometryOn D cl)

include h

theorem mono {X Y : Set α} (hXY : X ⊆ Y) (hY : Y ⊆ D) : cl X ⊆ cl Y :=
  h.trans (hXY.trans hY) hY (hXY.trans (h.extensive hY))

theorem induced {E A : Set α} (he : E ⊆ D) (ha : A ⊆ D) :
    IsPregeometryOn E (fun X => cl (X ∪ A) ∩ E) where
  bounded _ := inter_subset_right
  extensive hx := subset_inter (subset_union_left.trans
    (h.extensive (union_subset (hx.trans he) ha))) hx
  trans hx hy hs := by
    have hd := union_subset (hy.trans he) ha
    exact inter_subset_inter_left _ (h.trans (union_subset (hx.trans he) ha) hd
      (union_subset (hs.trans inter_subset_left) (subset_union_right.trans (h.extensive hd))))
  finitary := by
    intro X x hx hxcl
    obtain ⟨F, hf, fin, hmem⟩ := h.finitary (union_subset (hx.trans he) ha) hxcl.1
    refine ⟨F ∩ X, inter_subset_right, fin.inter_of_left _, ?_, hxcl.2⟩
    exact h.mono (show F ⊆ (F ∩ X) ∪ A by grind)
      (union_subset (inter_subset_right.trans (hx.trans he)) ha) hmem
  exchange := by
    intro X x y hx hxe hye hm hn
    simp only [insert_union] at hm ⊢
    exact ⟨h.exchange (union_subset (hx.trans he) ha) (he hxe) (he hye)
      hm.1 (fun hc => hn ⟨hc,hxe⟩), hye⟩

theorem independentSubset {I J : Set α} (hi : I ⊆ D) (ind : ClIndependent cl I)
    (hj : J ⊆ I) : ClIndependent cl J :=
  fun x hx hm => ind x (hj hx)
    (h.mono (sdiff_subset_sdiff_left hj) (sdiff_subset.trans hi) hm)

theorem extendBasis {I : Set α} (hi : I ⊆ D) (ind : ClIndependent cl I) :
    ∃ B, I ⊆ B ∧ ClBasis cl D B := by
  let S := {J : Set α | J ⊆ D ∧ ClIndependent cl J}
  have hf : Order.IsOfFiniteCharacter S := by
    intro J
    constructor
    · exact fun hj _ ht _ => ⟨ht.trans hj.1, h.independentSubset hj.1 hj.2 ht⟩
    intro ht
    have hj : J ⊆ D := fun x hx =>
      (ht {x} (singleton_subset_iff.mpr hx) (finite_singleton _)).1 (mem_singleton _)
    refine ⟨hj, ?_⟩
    intro x hx hm
    obtain ⟨F, hF, fin, hmem⟩ := h.finitary (sdiff_subset.trans hj) hm
    have sub : insert x F ⊆ J := insert_subset hx (hF.trans sdiff_subset)
    apply (ht _ sub (fin.insert x)).2 x (mem_insert _ _)
    exact h.mono (show F ⊆ insert x F \ {x} by grind) (sdiff_subset.trans (sub.trans hj)) hmem
  obtain ⟨B, hib, hb⟩ := hf.exists_maximal (x := I) ⟨hi,ind⟩
  obtain ⟨bd, bi⟩ := hb.prop
  refine ⟨B, hib, bd, bi, ?_⟩
  intro x hx
  by_contra hn
  have ins : ClIndependent cl (insert x B) := by
    intro y hy hm
    rcases eq_or_ne y x with rfl | ne
    · exact hn (h.mono (by grind) bd hm)
    have hyb : y ∈ B := by grind
    have sub : B \ {y} ⊆ D := sdiff_subset.trans bd
    apply hn
    apply h.mono (show insert y (B \ {y}) ⊆ B by grind) bd
    apply h.exchange sub (bd hyb) hx _ (bi y hyb)
    exact h.mono (by grind) (insert_subset hx sub) hm
  exact hn (h.extensive bd (hb.2 (show insert x B ∈ S from ⟨insert_subset hx bd, ins⟩)
    (subset_insert _ _) (mem_insert _ _)))

/-- If deleting b loses an independent point x, exchange b for x and
count the remaining independent points over the new parameter x. -/
theorem finiteComparison {I B : Set α} (hi : I ⊆ D) (ind : ClIndependent cl I)
    (hb : B ⊆ D) (fin : B.Finite) (span : I ⊆ cl B) : #I ≤ #B := by
  induction B, fin using Set.Finite.induction_on generalizing cl I with
  | empty =>
    have sub : I ⊆ ∅ := by
      intro x hx
      exact (ind x hx (h.mono (empty_subset _) (sdiff_subset.trans hi) (span hx))).elim
    exact mk_le_mk_of_subset sub
  | @insert b B hnot _ ih =>
    have bd : B ⊆ D := (subset_insert _ _).trans hb
    by_cases hs : I ⊆ cl B
    · exact (ih h hi ind bd hs).trans (mk_le_mk_of_subset (subset_insert _ _))
    obtain ⟨x,hx,hout⟩ := Set.not_subset.mp hs
    have xd := hi hx
    have xdB := insert_subset xd bd
    have swap := h.exchange bd xd (hb (mem_insert b B)) (span hx) hout
    have same := h.trans hb xdB
      (insert_subset swap ((subset_insert x B).trans (h.extensive xdB)))
    have rel := h.induced (Subset.rfl : D ⊆ D) (singleton_subset_iff.mpr xd)
    have rest : I \ {x} ⊆ D := sdiff_subset.trans hi
    have ri : ClIndependent (fun X => cl (X ∪ {x}) ∩ D) (I \ {x}) := by
      intro y hy hm
      apply ind y hy.1
      exact h.mono (show ((I \ {x}) \ {y}) ∪ {x} ⊆ I \ {y} by grind)
        (sdiff_subset.trans hi) hm.1
    have rs : I \ {x} ⊆ cl (B ∪ {x}) ∩ D := by
      rw [union_singleton]
      exact subset_inter (sdiff_subset.trans (span.trans same)) rest
    have bound := ih rel rest ri bd rs
    calc
      #I ≤ #(insert x (I \ {x}) : Set α) := mk_le_mk_of_subset (by grind)
      _ ≤ #(I \ {x} : Set α) + 1 := mk_insert_le
      _ ≤ #B + 1 := add_le_add bound le_rfl
      _ = _ := (mk_insert hnot).symm

/-- Cover I by the parts spanned by the finite subsets of B. -/
theorem cardinalComparison {I B : Set α} (hi : I ⊆ D) (ind : ClIndependent cl I)
    (hb : B ⊆ D) (span : I ⊆ cl B) : #I ≤ #B := by
  classical
  rcases B.finite_or_infinite with fin | inf
  · exact h.finiteComparison hi ind hb fin span
  have : Infinite B := inf.to_subtype
  let supportSet (s : Finset B) : Set α := Subtype.val '' (s : Set B)
  have sub (s : Finset B) : supportSet s ⊆ B := by
    rintro _ ⟨b, _, rfl⟩
    exact b.property
  let part (s : Finset B) := I ∩ cl (supportSet s)
  have cover : I ⊆ ⋃ s, part s := by
    intro x hx
    obtain ⟨F,hF,ff,xf⟩ := h.finitary hb (span hx)
    have fp : (Subtype.val ⁻¹' F : Set B).Finite := ff.preimage Subtype.val_injective.injOn
    refine mem_iUnion.mpr ⟨fp.toFinset,hx,h.mono ?_ ((sub _).trans hb) xf⟩
    intro y hy
    exact ⟨⟨y,hF hy⟩,fp.mem_toFinset.mpr hy,rfl⟩
  have bound (s : Finset B) : #(part s) ≤ #B := by
    have hs : (supportSet s).Finite := s.finite_toSet.image _
    exact (h.finiteComparison (inter_subset_left.trans hi)
      (h.independentSubset hi ind inter_subset_left) ((sub s).trans hb) hs
      inter_subset_right).trans (mk_le_mk_of_subset (sub s))
  calc
    #I ≤ #(⋃ s, part s) := mk_le_mk_of_subset cover
    _ ≤ Cardinal.sum (fun s => #(part s)) := mk_iUnion_le_sum_mk
    _ ≤ Cardinal.sum (fun _ : Finset B => #B) := Cardinal.sum_le_sum _ _ bound
    _ = #B := by rw [sum_const', mk_finset_of_infinite, mul_eq_self (aleph0_le_mk B)]

theorem basisCardinal {B C : Set α} (hb : ClBasis cl D B) (hc : ClBasis cl D C) :
    #B = #C :=
  le_antisymm
    (h.cardinalComparison hb.1 hb.2.1 hc.1 (hb.1.trans hc.2.2))
    (h.cardinalComparison hc.1 hc.2.1 hb.1 (hc.1.trans hb.2.2))

end JointFoundations.FND03.IsPregeometryOn

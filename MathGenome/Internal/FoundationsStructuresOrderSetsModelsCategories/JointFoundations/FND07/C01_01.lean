import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.OrderData
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Bounds.OrderIso

universe u v
namespace JointFoundations.FND07

theorem preorderRelation_iff :
  ∀ {P : Type u} (r : P → P → Prop),
    (∃ o : Preorder P, o.le = r) ↔
    (∀ x, r x x) ∧ (∀ x y z, r x y → r y z → r x z) := by
  intro P r
  constructor
  · rintro ⟨o, rfl⟩
    exact ⟨o.le_refl, o.le_trans⟩
  · rintro ⟨hr, ht⟩
    exact ⟨{ le := r, le_refl := hr, le_trans := ht }, rfl⟩

theorem partialOrderRelation_iff :
  ∀ {P : Type u} [Preorder P],
    (∃ o : PartialOrder P, o.le = ((· ≤ ·) : P → P → Prop)) ↔
    (∀ x y : P, x ≤ y → y ≤ x → x = y) := by
  intro P inst
  constructor
  · rintro ⟨o, h⟩
    intro x y hxy hyx
    apply o.le_antisymm
    · exact (congrFun (congrFun h x) y).mpr hxy
    · exact (congrFun (congrFun h y) x).mpr hyx
  · intro ha
    exact ⟨{ toPreorder := inst, le_antisymm := ha }, rfl⟩

theorem chainOn_iff_comparable :
  ∀ {P : Type u} [Preorder P] {D : Set P},
    ChainOn D ↔ ∀ x ∈ D, ∀ y ∈ D, x ≤ y ∨ y ≤ x := by
  intro P _ D
  constructor
  · exact fun h _ hx _ hy => h.total hx hy
  · exact fun h x hx y hy _ => h x hx y hy

theorem dir_iff_finite_bounds :
  ∀ {P : Type u} [Preorder P] {D : Set P},
    Dir D ↔ ∀ S : Set P, S ⊆ D → S.Finite → ∃ b ∈ D, ∀ a ∈ S, a ≤ b := by
  intro P _ D
  constructor
  · rintro ⟨hne, hd⟩ S hsub hfin
    induction S, hfin using Set.Finite.induction_on with
    | empty =>
      obtain ⟨b, hb⟩ := hne
      exact ⟨b, hb, fun _ ha => False.elim ha⟩
    | @insert x S _ _ ih =>
      obtain ⟨hx, hs⟩ := Set.insert_subset_iff.mp hsub
      obtain ⟨b, hb, hub⟩ := ih hs
      obtain ⟨c, hc, hxc, hbc⟩ := hd x hx b hb
      refine ⟨c, hc, ?_⟩
      intro a ha
      rcases Set.mem_insert_iff.mp ha with rfl | ha
      · exact hxc
      · exact le_trans (hub a ha) hbc
  · intro h
    obtain ⟨b, hb, _⟩ := h ∅ (Set.empty_subset D) Set.finite_empty
    refine ⟨⟨b, hb⟩, ?_⟩
    intro x hx y hy
    obtain ⟨c, hc, hub⟩ := h {x, y} (Set.insert_subset_iff.mpr ⟨hx, Set.singleton_subset_iff.mpr hy⟩) (Set.finite_singleton y |>.insert x)
    exact ⟨c, hc, hub x (by simp), hub y (by simp)⟩

theorem dir_of_nonempty_chain :
  ∀ {P : Type u} [Preorder P] {D : Set P},
    D.Nonempty → ChainOn D → Dir D := by
  intro P _ D hn h
  exact ⟨hn, h.directedOn⟩

theorem injective_of_comparison_iff :
  ∀ {P : Type u} {Q : Type v} [PartialOrder P] [Preorder Q] {f : P → Q},
    (∀ x y, f x ≤ f y ↔ x ≤ y) → Function.Injective f := by
  intro P Q _ _ f h x y he
  exact le_antisymm ((h x y).mp he.le) ((h y x).mp he.ge)

theorem orderEmbedding_iff_comparison :
  ∀ {P : Type u} {Q : Type v} [PartialOrder P] [Preorder Q] {f : P → Q},
    (∃ e : P ↪o Q, ⇑e = f) ↔ (∀ x y, f x ≤ f y ↔ x ≤ y) := by
  intro P Q _ _ f
  constructor
  · rintro ⟨e, rfl⟩ x y
    exact e.le_iff_le
  · intro h
    exact ⟨OrderEmbedding.ofMapLEIff f h, rfl⟩

theorem orderIso_iff_surjective_comparison :
  ∀ {P : Type u} {Q : Type v} [PartialOrder P] [PartialOrder Q] {f : P → Q},
    (∃ e : P ≃o Q, ⇑e = f) ↔ Function.Surjective f ∧ (∀ x y, f x ≤ f y ↔ x ≤ y) := by
  intro P Q _ _ f
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨e.surjective, fun _ _ => e.le_iff_le⟩
  · rintro ⟨hs, h⟩
    exact ⟨{ toEquiv := Equiv.ofBijective f ⟨injective_of_comparison_iff h, hs⟩
             map_rel_iff' := fun {x y} => h x y }, rfl⟩

theorem orderIso_image_isJoin :
  ∀ {P : Type u} {Q : Type v} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) {A : Set P} {p : P}, IsJoin A p → IsJoin (e '' A) (e p) := by
  intro P Q _ _ e A p h
  exact e.isLUB_image'.mpr h

theorem orderIso_image_isMeet :
  ∀ {P : Type u} {Q : Type v} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) {A : Set P} {p : P}, IsMeet A p → IsMeet (e '' A) (e p) := by
  intro P Q _ _ e A p h
  exact e.isGLB_image'.mpr h

end JointFoundations.FND07

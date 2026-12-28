import Mathlib.Order.Setoid.Partition

namespace JointFoundations.FND01.C02_01

universe u

theorem partition_iff_cover :
    ∀ {X : Type u} (P : Set (Set X)),
      Setoid.IsPartition P ↔
        (∀ B ∈ P, B.Nonempty) ∧ P.PairwiseDisjoint id ∧ ⋃₀ P = Set.univ := by
  intro X P
  constructor
  · intro h
    exact ⟨fun _ hB => Setoid.nonempty_of_mem_partition h hB,
      h.pairwiseDisjoint, h.sUnion_eq_univ⟩
  · rintro ⟨hne, hd, hu⟩
    exact ⟨fun h => (hne ∅ h).ne_empty rfl, Setoid.eqv_classes_of_disjoint_union hu hd⟩

theorem empty_partition_iff :
    ∀ {X : Type u} [IsEmpty X] (P : Set (Set X)),
      Setoid.IsPartition P ↔ P = ∅ := by
  intro X _ P
  constructor
  · intro h
    apply Set.eq_empty_of_forall_notMem
    intro B hB
    obtain ⟨x, _⟩ := Setoid.nonempty_of_mem_partition h hB
    exact isEmptyElim x
  · rintro rfl
    exact ⟨by simp, fun x => isEmptyElim x⟩

theorem classes_partition :
    ∀ {X : Type u} (r : Setoid X), Setoid.IsPartition r.classes := by
  exact fun r => r.isPartition_classes

theorem same_block :
    ∀ {X : Type u} (P : Set (Set X)) (h : Setoid.IsPartition P) (x y : X),
      Setoid.mkClasses P h.2 x y ↔ ∃ B ∈ P, x ∈ B ∧ y ∈ B := by
  intro X P h x y
  rw [Setoid.rel_iff_exists_classes, Setoid.classes_mkClasses P h]

theorem recover_relation :
    ∀ {X : Type u} (r : Setoid X),
      Setoid.mkClasses r.classes r.isPartition_classes.2 = r := by
  exact fun r => r.mkClasses_classes

theorem recover_partition :
    ∀ {X : Type u} (P : Set (Set X)) (h : Setoid.IsPartition P),
      (Setoid.mkClasses P h.2).classes = P := by
  exact fun P h => Setoid.classes_mkClasses P h

theorem class_eq_iff :
    ∀ {X : Type u} (r : Setoid X) (x y : X),
      {u | r u x} = {u | r u y} ↔ r x y := by
  intro X r x y
  constructor
  · intro h
    change x ∈ {u | r u y}
    rw [← h]
    exact r.refl x
  · intro h
    exact Set.ext fun _ => ⟨fun hx => r.trans hx h, fun hy => r.trans hy (r.symm h)⟩

theorem quotient_projection :
    ∀ {X : Type u} (r : Setoid X),
      (∀ x, (r.quotientEquivClasses (Quotient.mk r x) : Set X) = {u | r u x}) ∧
      Function.Surjective (Quotient.mk r) ∧
      (∀ x y, Quotient.mk r x = Quotient.mk r y ↔ r x y) := by
  intro X r
  exact ⟨r.quotientEquivClasses_mk_eq, Quotient.mk_surjective,
    fun _ _ => ⟨Quotient.exact, Quotient.sound⟩⟩

end JointFoundations.FND01.C02_01

import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.ScottData

namespace JointFoundations.FND07

universe u

theorem scottTopology_axioms (P : Type u) [PartialOrder P] (_hP : IsDcpo P) :
    letI := Topology.scott P Set.univ
    (∀ U : Set P, IsOpen U ↔ IsUpperSet U ∧
      ∀ D : Set P, Dir D → ∀ x : P, IsJoin D x → x ∈ U → (D ∩ U).Nonempty) ∧
    IsOpen (∅ : Set P) ∧ IsOpen (Set.univ : Set P) ∧
    (∀ U V : Set P, IsOpen U → IsOpen V → IsOpen (U ∩ V)) ∧
    (∀ S : Set (Set P), (∀ U ∈ S, IsOpen U) → IsOpen (⋃₀ S)) := by
  let := Topology.scott P Set.univ
  exact ⟨scottOpen_iff, isOpen_empty, isOpen_univ, fun _ _ h k => h.inter k,
    fun _ h => isOpen_sUnion h⟩

variable {P : Type u} [PartialOrder P]

theorem scottClosed_iff (_hP : IsDcpo P) (C : Set P) :
    @IsClosed P (Topology.scott P Set.univ) C ↔ IsLowerSet C ∧
      ∀ D : Set P, D ⊆ C → Dir D → ∀ x : P, IsJoin D x → x ∈ C := by
  let := Topology.scott P Set.univ
  let : Topology.IsScott P Set.univ := ⟨rfl⟩
  refine (Topology.IsScott.isClosed_iff_isLowerSet_and_dirSupClosed (s := C)).trans
    (and_congr_right fun _ => ?_)
  exact ⟨fun h _ hs hd _ hx => h hs hd.1 hd.2 hx,
    fun h D hs hn hd x hx => h D hs ⟨hn, hd⟩ x hx⟩

theorem scottClosure_singleton (_hP : IsDcpo P) (y : P) :
    @closure P (Topology.scott P Set.univ) {y} = principalLower y := by
  let := Topology.scott P Set.univ
  let : Topology.IsScott P Set.univ := ⟨rfl⟩
  exact Topology.IsScott.closure_singleton

theorem mem_scottClosure_singleton_iff (hP : IsDcpo P) (x y : P) :
    x ∈ @closure P (Topology.scott P Set.univ) {y} ↔ x ≤ y := by
  rw [scottClosure_singleton hP]
  exact Set.mem_Iic

theorem scottT0 (P : Type u) [PartialOrder P] (hP : IsDcpo P) :
    @T0Space P (Topology.scott P Set.univ) := by
  let := Topology.scott P Set.univ
  refine (t0Space_iff_inseparable P).2 ?_
  intro x y h
  have he := inseparable_iff_closure_eq.mp h
  apply le_antisymm
  · apply (mem_scottClosure_singleton_iff hP x y).mp
    rw [← he]
    exact subset_closure (Set.mem_singleton x)
  · apply (mem_scottClosure_singleton_iff hP y x).mp
    rw [he]
    exact subset_closure (Set.mem_singleton y)

theorem scottClosure_directed (hP : IsDcpo P) (D : Set P) (hd : Dir D)
    (x : P) (hx : IsJoin D x) :
    @closure P (Topology.scott P Set.univ) D = principalLower x := by
  let := Topology.scott P Set.univ
  apply Set.Subset.antisymm
  · refine closure_minimal (show D ⊆ principalLower x from hx.1) ?_
    rw [← scottClosure_singleton hP]
    exact isClosed_closure
  · obtain ⟨hl, hs⟩ := (scottClosed_iff hP (closure D)).mp isClosed_closure
    exact hl.Iic_subset (hs D subset_closure hd x hx)

end JointFoundations.FND07

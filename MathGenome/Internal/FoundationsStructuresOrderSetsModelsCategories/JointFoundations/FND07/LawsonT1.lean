import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.C06_01

namespace JointFoundations.FND07

universe u

theorem lower_lawson_equations :
    (∀ (P : Type u) [PartialOrder P],
      Topology.lower P = TopologicalSpace.generateFrom
        {U : Set P | ∃ a : P, (principalUpper a)ᶜ = U}) ∧
    (∀ (P : Type u) [PartialOrder P],
      Topology.lawson P = TopologicalSpace.generateFrom
        ({U : Set P | ∃ a : P, (principalUpper a)ᶜ = U} ∪
         {U : Set P | @IsOpen P (Topology.scott P Set.univ) U})) :=
  ⟨lower_eq_generateFrom, lawson_eq_generateFrom⟩

variable {P : Type u} [PartialOrder P]

theorem lawsonClosed_principalLower (hP : IsDcpo P) (x : P) :
    @IsClosed P (Topology.lawson P) (principalLower x) := by
  have h : @IsClosed P (Topology.scott P Set.univ) (principalLower x) := by
    let := Topology.scott P Set.univ
    rw [← scottClosure_singleton hP]
    exact isClosed_closure
  exact h.mono Topology.lawson_le_scott

theorem lawsonClosed_principalUpper (x : P) :
    @IsClosed P (Topology.lawson P) (principalUpper x) := by
  let := Topology.lawson P
  apply isOpen_compl_iff.mp
  rw [lawson_eq_generateFrom]
  exact TopologicalSpace.isOpen_generateFrom_of_mem (Or.inl ⟨x, rfl⟩)

theorem lawsonT1 (P : Type u) [PartialOrder P] (hP : IsDcpo P) :
    @T1Space P (Topology.lawson P) := by
  let := Topology.lawson P
  constructor
  intro x
  have he : principalLower x ∩ principalUpper x = {x} := by
    ext y
    exact ⟨fun h => le_antisymm h.1 h.2, fun h => by
      obtain rfl : y = x := h
      exact ⟨le_rfl, le_rfl⟩⟩
  rw [← he]
  exact (lawsonClosed_principalLower hP x).inter (lawsonClosed_principalUpper x)

end JointFoundations.FND07

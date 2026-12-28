import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.OrderData
import Mathlib.Topology.Order.LawsonTopology

namespace JointFoundations.FND07

universe u

/-- Only existing directed joins are tested, so the criterion works even before
assuming directed completeness. -/
theorem scottOpen_iff {P : Type u} [PartialOrder P] (U : Set P) :
    @IsOpen P (Topology.scott P Set.univ) U ↔ IsUpperSet U ∧
      ∀ D : Set P, Dir D → ∀ x : P, IsJoin D x → x ∈ U → (D ∩ U).Nonempty := by
  let := Topology.scott P Set.univ
  let : Topology.IsScott P Set.univ := ⟨rfl⟩
  refine (Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn
    (D := Set.univ) (s := U)).trans (and_congr_right fun _ => ?_)
  constructor
  · intro h D hD x hx
    exact h (Set.mem_univ D) hD.1 hD.2 hx
  · intro h D _ hn hd x hx
    exact h D ⟨hn, hd⟩ x hx

theorem lower_eq_generateFrom (P : Type u) [PartialOrder P] :
    Topology.lower P = TopologicalSpace.generateFrom
      {U : Set P | ∃ a : P, (principalUpper a)ᶜ = U} := rfl

theorem lawson_eq_generateFrom (P : Type u) [PartialOrder P] :
    Topology.lawson P = TopologicalSpace.generateFrom
      ({U : Set P | ∃ a : P, (principalUpper a)ᶜ = U} ∪
       {U : Set P | @IsOpen P (Topology.scott P Set.univ) U}) := by
  rw [generateFrom_union, TopologicalSpace.generateFrom_setOfPred_isOpen]
  rfl

end JointFoundations.FND07

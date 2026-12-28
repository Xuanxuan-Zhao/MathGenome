import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.OrderData
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.LatticeAxioms
import Mathlib.Order.Bounds.Basic

universe u
namespace JointFoundations.FND07

open Specs.JointFoundations.FND07 (BinaryLatticeLaws)

theorem lawsOfBinaryBounds {α : Type u} [Nonempty α] [PartialOrder α]
    (j m : α → α → α) (hj : ∀ x y, IsJoin {x, y} (j x y))
    (hm : ∀ x y, IsMeet {x, y} (m x y)) : BinaryLatticeLaws j m := by
  let := Lattice.ofIsLUBofIsGLB j m hj hm
  exact ⟨sup_comm, sup_assoc, sup_idem, inf_comm, inf_assoc, inf_idem,
    fun x y => inf_eq_left.mpr (le_sup_left : x ≤ x ⊔ y),
    fun x y => sup_eq_left.mpr (inf_le_left : x ⊓ y ≤ x)⟩

theorem orderOfBinaryLaws {α : Type u} [Nonempty α] (j m : α → α → α)
    (h : BinaryLatticeLaws j m) :
    ∃ ord : PartialOrder α,
      letI := ord
      (∀ x y, x ≤ y ↔ m x y = x) ∧
      (∀ x y, x ≤ y ↔ j x y = y) ∧
      (∀ x y, IsJoin {x, y} (j x y)) ∧
      (∀ x y, IsMeet {x, y} (m x y)) := by
  obtain ⟨jc, ja, _, mc, ma, _, mj, jm⟩ := h
  let : Max α := ⟨j⟩
  let : Min α := ⟨m⟩
  -- The constructor derives idempotence from the two absorption laws.
  let lat : Lattice α := Lattice.mk' jc ja mc ma jm mj
  exact ⟨lat.toPartialOrder, fun _ _ => inf_eq_left.symm, fun _ _ => sup_eq_right.symm,
    fun _ _ => isLUB_pair, fun _ _ => isGLB_pair⟩

end JointFoundations.FND07

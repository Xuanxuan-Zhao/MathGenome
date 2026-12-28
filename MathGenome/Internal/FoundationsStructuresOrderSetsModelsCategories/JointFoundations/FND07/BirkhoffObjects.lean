import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.C01_02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.BirkhoffObjects

universe u
namespace JointFoundations.FND07

abbrev J (D : Type u) [SemilatticeSup D] := Specs.JointFoundations.FND07.J D

theorem birkhoffLattice :
  ∀ (D : Type u) [DistribLattice D] [Finite D] [Nonempty D],
    ∃ b : BoundedOrder D, letI := b
      (∀ j : D, SupIrred j ↔ j ≠ ⊥ ∧ ∀ x y : D, j = x ⊔ y → j = x ∨ j = y) ∧
      ∃ e : D ≃o Down (J D),
        (∀ a (j : J D), j ∈ e a ↔ j.val ≤ a) ∧
        (∀ A : Down (J D), IsJoin (Subtype.val '' (A : Set (J D))) (e.symm A)) ∧
        e ⊥ = ⊥ ∧ e ⊤ = ⊤ ∧
        (∀ a c, e (a ⊔ c) = e a ⊔ e c) ∧
        (∀ a c, e (a ⊓ c) = e a ⊓ e c) := by
  intro D _ _ _
  classical
  let := Fintype.ofFinite D
  let := Fintype.toBoundedOrder D
  refine ⟨inferInstance, ?_, ?_⟩
  · intro j
    constructor
    · intro h
      refine ⟨h.ne_bot, fun x y he => ?_⟩
      exact (h.2 he.symm).imp Eq.symm Eq.symm
    · rintro ⟨hne, h⟩
      exact ⟨fun hm => hne hm.eq_bot, fun x y he => (h x y he.symm).imp Eq.symm Eq.symm⟩
  · let e : D ≃o Down (J D) := OrderIso.lowerSetSupIrred
    have mem (a : D) (j : J D) : j ∈ e a ↔ j.val ≤ a := Iff.rfl
    refine ⟨e, mem, ?_, e.map_bot, e.map_top, e.map_sup, e.map_inf⟩
    intro A
    constructor
    · rintro _ ⟨j, hj, rfl⟩
      apply (mem _ j).mp
      rwa [e.apply_symm_apply]
    · intro a ha
      apply e.symm_apply_le.mpr
      intro j hj
      exact (mem a j).mpr (ha ⟨j, hj, rfl⟩)

theorem birkhoffPoset :
  ∀ (P : Type u) [PartialOrder P] [Finite P],
    (∀ A : Down P, SupIrred A ↔ ∃ p : P, LowerSet.Iic p = A) ∧
    ∃ e : P ≃o J (Down P), ∀ p, (e p).val = LowerSet.Iic p := by
  intro P _ _
  exact ⟨fun _ => LowerSet.supIrred_iff_of_finite, OrderIso.supIrredLowerSet, fun _ => rfl⟩

end JointFoundations.FND07

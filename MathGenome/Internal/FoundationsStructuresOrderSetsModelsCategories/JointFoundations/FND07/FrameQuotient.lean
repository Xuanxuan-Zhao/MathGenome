import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.FixedFrame
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.C03_02

universe u v

namespace JointFoundations.FND07

theorem frameQuotient {L : Type u} {M : Type v} [Order.Frame L] [Order.Frame M]
    (q : FrameHom L M) (hq : Function.Surjective q) :
    let r : M → L := fun y => sSup {x | q x ≤ y}
    GaloisConnection q r ∧ Function.RightInverse r q ∧
    ∃ (j : Nucleus L) (e : M ≃o Set.range j),
      ⇑j = r ∘ q ∧ Set.range j = Set.range r ∧
      (∀ y, (e y).val = r y) ∧ (∀ x, e.symm x = q x.val) ∧
      (e : FrameHom M (Set.range j)).comp q = j.restrict ∧
      (e.symm : FrameHom (Set.range j) M).comp j.restrict = q := by
  let r : M → L := fun y => sSup {x | q x ≤ y}
  have gc : GaloisConnection q r :=
    (upperAdjointCriterion q).2 (fun S => map_sSup q S)
  have sec : Function.RightInverse r q := by
    intro y
    obtain ⟨x, rfl⟩ := hq y
    exact le_antisymm (gc.l_u_le _) (gc.monotone_l (gc.le_u_l x))
  let j : Nucleus L := {
    toFun := r ∘ q
    le_apply' := gc.le_u_l
    idempotent' := fun x => (congrArg r (sec (q x))).le
    map_inf' := fun x y => (congrArg r (map_inf q x y)).trans gc.u_inf
  }
  have fixed (x : Set.range j) : r (q x.val) = x.val :=
    (nucleusFixed j x.val).mp x.property
  let e : M ≃o Set.range j := {
    toFun := fun y => ⟨r y, ⟨r y, congrArg r (sec y)⟩⟩
    invFun := fun x => q x.val
    left_inv := sec
    right_inv := fun x => Subtype.ext (fixed x)
    map_rel_iff' := by
      intro a b
      change r a ≤ r b ↔ a ≤ b
      rw [← gc (r a) b, sec a]
  }
  refine ⟨gc, sec, j, e, rfl, ?_, fun _ => rfl, fun _ => rfl,
    FrameHom.ext (fun _ => Subtype.ext rfl), FrameHom.ext (fun x => sec (q x))⟩
  exact Set.Subset.antisymm (by rintro _ ⟨x, rfl⟩; exact ⟨q x, rfl⟩)
    (by rintro _ ⟨y, rfl⟩; exact (e y).property)

end JointFoundations.FND07

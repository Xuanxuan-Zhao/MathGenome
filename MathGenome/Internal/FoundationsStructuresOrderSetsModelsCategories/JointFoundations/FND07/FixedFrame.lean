import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.FixedFrame

universe u

namespace JointFoundations.FND07

variable {L : Type u} [Order.Frame L]

theorem nucleusCharacterization (f : L → L) :
    (∃ j : Nucleus L, ⇑j = f) ↔
      Monotone f ∧ (∀ x, x ≤ f x) ∧ (∀ x, f (f x) = f x) ∧
      (∀ x y, f (x ⊓ y) = f x ⊓ f y) ∧ f ⊤ = ⊤ := by
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨j.monotone, fun _ => j.le_apply, j.idempotent,
      fun _ _ => j.map_inf, map_top j⟩
  · rintro ⟨_, he, hi, hm, _⟩
    exact ⟨{ toFun := f, le_apply' := he, idempotent' := fun x => (hi x).le,
             map_inf' := hm }, rfl⟩

variable (j k : Nucleus L)

theorem nucleusFixed (x : L) : x ∈ Set.range j ↔ j x = x :=
  Nucleus.mem_range

theorem fixedFrameInf (S : Set (Set.range j)) :
    (sInf S).val = sInf (Subtype.val '' S) := rfl

theorem fixedFrameSup (S : Set (Set.range j)) :
    (sSup S).val = j (sSup (Subtype.val '' S)) := rfl

theorem nucleusProjection :
    Function.Surjective (j.restrict : FrameHom L (Set.range j)) ∧
    ∀ x, (j.restrict x).val = j x :=
  ⟨fun y => ⟨y.val, Subtype.ext (Nucleus.mem_range.mp y.property)⟩, fun _ => rfl⟩

theorem nucleusOrder :
    (j ≤ k ↔ Set.range k ⊆ Set.range j) ∧
    (j ≤ k ↔ k ∘ j = ⇑k) := by
  refine ⟨Nucleus.range_subset_range.symm, ?_, ?_⟩
  · intro h
    funext x
    exact le_antisymm ((k.monotone (h x)).trans (k.idempotent x).le)
      (k.monotone j.le_apply)
  · intro h x
    exact k.le_apply.trans_eq (congrFun h x)

theorem nucleusFactor (h : j ≤ k) :
    ∃ p : FrameHom (Set.range j) (Set.range k),
      (∀ x, p x = k.restrict x.val) ∧ p.comp j.restrict = k.restrict ∧
      Function.Surjective p := by
  have absorb (x : L) : k.restrict (j x) = k.restrict x :=
    Subtype.ext (congrFun ((nucleusOrder j k).2.mp h) x)
  let p : FrameHom (Set.range j) (Set.range k) := {
    toFun := fun x => k.restrict x.val
    map_top' := map_top k.restrict
    map_inf' := fun x y => map_inf k.restrict x.val y.val
    map_sSup' := by
      intro S
      rw [fixedFrameSup, absorb, map_sSup, Set.image_image]
  }
  refine ⟨p, fun _ => rfl, DFunLike.ext _ _ absorb, ?_⟩
  intro y
  obtain ⟨x, hx⟩ := (nucleusProjection k).1 y
  exact ⟨j.restrict x, (absorb x).trans hx⟩

end JointFoundations.FND07

import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.C05_01
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.GroupCones

namespace JointFoundations.FND07.C05_01
universe u v
variable {G : Type u} [AddCommGroup G]

theorem TranslationOrder.difference {r : G → G → Prop} (h : TranslationOrder r)
    (x y : G) : r x y ↔ y - x ∈ cone r := by
  change r x y ↔ r 0 (y - x)
  constructor
  · intro a
    simpa [sub_eq_add_neg] using h.translate (-x) a
  · intro a
    simpa using h.translate x a

theorem fromOrder (r : G → G → Prop) (h : TranslationOrder r) :
    AddCone (cone r) ∧ rel (cone r) = r := by
  refine ⟨⟨h.refl 0, ?_, ?_⟩, ?_⟩
  · intro x y a b
    exact h.trans b (by simpa using h.translate y (show r 0 x from a))
  · intro x a b
    exact h.antisymm (by simpa using h.translate x (show r 0 (-x) from b)) a
  · funext x y
    exact propext (h.difference x y).symm

theorem fromCone (P : Set G) (h : AddCone P) :
    TranslationOrder (rel P) ∧ cone (rel P) = P := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x
    simpa [rel] using h.zero_mem
  · intro x y z a b
    change y - x ∈ P at a
    change z - y ∈ P at b
    simpa [rel] using h.add_mem b a
  · intro x y a b
    change x - y ∈ P at b
    exact sub_eq_zero.mp (h.pointed b (by simpa [rel] using a))
  · intro g x y a
    simpa [rel] using a
  · funext x
    change (x - 0 ∈ P) = (x ∈ P)
    simp

theorem total (r : G → G → Prop) (h : TranslationOrder r) :
    (∀ x y, r x y ∨ r y x) ↔ ∀ x, x ∈ cone r ∨ -x ∈ cone r := by
  constructor
  · intro t x
    exact (t 0 x).imp_right fun a => by simpa using (h.difference x 0).mp a
  · intro t x y
    rw [h.difference x y, h.difference y x]
    simpa using t (y - x)

theorem mapCriterion {G : Type u} {H : Type v} [AddCommGroup G] [AddCommGroup H]
    (r : G → G → Prop) (s : H → H → Prop) (hr : TranslationOrder r)
    (hs : TranslationOrder s) (f : G →+ H) :
    (∀ x y, r x y → s (f x) (f y)) ↔ ∀ x, x ∈ cone r → f x ∈ cone s := by
  constructor
  · intro m x a
    change s 0 (f x)
    simpa using m 0 x a
  · intro m x y a
    apply (hs.difference _ _).mpr
    simpa using m _ ((hr.difference x y).mp a)

theorem mulFromOrder : Specs.mulFromOrder.{u} := @GroupCones.fromOrder.{u}
theorem mulFromCone : Specs.mulFromCone.{u} := @GroupCones.fromCone.{u}
theorem mulTotal : Specs.mulTotal.{u} := @GroupCones.total.{u}

end JointFoundations.FND07.C05_01

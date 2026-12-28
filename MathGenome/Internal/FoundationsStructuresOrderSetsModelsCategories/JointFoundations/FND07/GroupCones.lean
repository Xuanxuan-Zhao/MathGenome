import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.GroupCones
import Mathlib.Algebra.Group.Basic

namespace JointFoundations.FND07.GroupCones
universe u v
variable {G : Type u} [Group G] {r : G → G → Prop}

theorem BiOrder.difference (h : BiOrder r) (x y : G) :
    r x y ↔ x⁻¹ * y ∈ cone r := by
  change r x y ↔ r 1 (x⁻¹ * y)
  constructor
  · intro a
    simpa using h.left x⁻¹ a
  · intro a
    simpa using h.left x a

theorem fromOrder (r : G → G → Prop) (h : BiOrder r) :
    IsCone (cone r) ∧ rel (cone r) = r := by
  refine ⟨⟨h.refl 1, ?_, ?_, ?_⟩, ?_⟩
  · intro x y a b
    exact h.trans a (by simpa using h.left x (show r 1 y from b))
  · intro x a b
    exact h.antisymm (by simpa using h.left x (show r 1 x⁻¹ from b)) a
  · intro g x
    change r 1 (g * x * g⁻¹) ↔ r 1 x
    constructor
    · intro a
      simpa using h.left g⁻¹ (h.right g a)
    · intro a
      simpa using h.right g⁻¹ (h.left g a)
  · funext x y
    exact propext (h.difference x y).symm

theorem fromCone (P : Set G) (h : IsCone P) :
    BiOrder (rel P) ∧ cone (rel P) = P := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x
    simpa [rel] using h.unit_mem
  · intro x y z a b
    change x⁻¹ * y ∈ P at a
    change y⁻¹ * z ∈ P at b
    simpa [rel, mul_assoc] using h.product a b
  · intro x y a b
    change x⁻¹ * y ∈ P at a
    have e := h.pointed a (by simpa [rel] using b)
    exact (inv_mul_eq_one.mp e)
  · intro g x y a
    simpa [rel, mul_assoc] using a
  · intro g x y a
    simpa [rel, mul_assoc] using (h.conjugate g⁻¹ (x⁻¹ * y)).mpr a
  · funext x
    change ((1 : G)⁻¹ * x ∈ P) = (x ∈ P)
    simp

theorem total (r : G → G → Prop) (h : BiOrder r) :
    (∀ x y, r x y ∨ r y x) ↔ ∀ x, x ∈ cone r ∨ x⁻¹ ∈ cone r := by
  constructor
  · intro t x
    exact (t 1 x).imp_right fun a => by simpa using (h.difference x 1).mp a
  · intro t x y
    rw [h.difference x y, h.difference y x]
    simpa using t (x⁻¹ * y)

theorem mapCriterion {G : Type u} {H : Type v} [Group G] [Group H]
    (r : G → G → Prop) (s : H → H → Prop) (hr : BiOrder r) (hs : BiOrder s)
    (f : G →* H) : (∀ x y, r x y → s (f x) (f y)) ↔
      ∀ x, x ∈ cone r → f x ∈ cone s := by
  constructor
  · intro m x a
    change s 1 (f x)
    simpa using m 1 x a
  · intro m x y a
    apply (hs.difference _ _).mpr
    simpa using m _ ((hr.difference x y).mp a)

end JointFoundations.FND07.GroupCones

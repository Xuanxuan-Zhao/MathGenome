import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Set.Defs

namespace JointFoundations.FND07.GroupCones
universe u v
variable {G : Type u} [Group G]

structure BiOrder (r : G → G → Prop) : Prop where
  refl : ∀ x, r x x
  trans : ∀ {x y z}, r x y → r y z → r x z
  antisymm : ∀ {x y}, r x y → r y x → x = y
  left : ∀ g, ∀ {x y}, r x y → r (g * x) (g * y)
  right : ∀ g, ∀ {x y}, r x y → r (x * g) (y * g)

/-- Submonoid conditions on the carrier, pointedness and conjugation invariance. -/
structure IsCone (P : Set G) : Prop where
  unit_mem : 1 ∈ P
  product : ∀ {x y}, x ∈ P → y ∈ P → x * y ∈ P
  pointed : ∀ {x}, x ∈ P → x⁻¹ ∈ P → x = 1
  conjugate : ∀ g x, g * x * g⁻¹ ∈ P ↔ x ∈ P

def cone (r : G → G → Prop) : Set G := {x | r 1 x}
def rel (P : Set G) (x y : G) : Prop := x⁻¹ * y ∈ P

namespace Specs

def fromOrder : Prop :=
  ∀ {G : Type u} [Group G] (r : G → G → Prop), BiOrder r →
    IsCone (cone r) ∧ rel (cone r) = r

def fromCone : Prop :=
  ∀ {G : Type u} [Group G] (P : Set G), IsCone P →
    BiOrder (rel P) ∧ cone (rel P) = P

def total : Prop :=
  ∀ {G : Type u} [Group G] (r : G → G → Prop), BiOrder r →
    ((∀ x y, r x y ∨ r y x) ↔ ∀ x, x ∈ cone r ∨ x⁻¹ ∈ cone r)

def mapCriterion : Prop :=
  ∀ {G : Type u} {H : Type v} [Group G] [Group H]
    (r : G → G → Prop) (s : H → H → Prop), BiOrder r → BiOrder s →
    ∀ f : G →* H, ((∀ x y, r x y → s (f x) (f y)) ↔
      ∀ x, x ∈ cone r → f x ∈ cone s)

end Specs
end JointFoundations.FND07.GroupCones

import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.GroupCones

namespace JointFoundations.FND07.C05_01
universe u v
variable {G : Type u} [AddCommGroup G]

structure TranslationOrder (r : G → G → Prop) : Prop where
  refl : ∀ x, r x x
  trans : ∀ {x y z}, r x y → r y z → r x z
  antisymm : ∀ {x y}, r x y → r y x → x = y
  translate : ∀ g, ∀ {x y}, r x y → r (x + g) (y + g)

structure AddCone (P : Set G) : Prop where
  zero_mem : 0 ∈ P
  add_mem : ∀ {x y}, x ∈ P → y ∈ P → x + y ∈ P
  pointed : ∀ {x}, x ∈ P → -x ∈ P → x = 0

def cone (r : G → G → Prop) : Set G := {x | r 0 x}
def rel (P : Set G) (x y : G) : Prop := y - x ∈ P

namespace Specs

def fromOrder : Prop :=
  ∀ {G : Type u} [AddCommGroup G] (r : G → G → Prop), TranslationOrder r →
    AddCone (cone r) ∧ rel (cone r) = r

def fromCone : Prop :=
  ∀ {G : Type u} [AddCommGroup G] (P : Set G), AddCone P →
    TranslationOrder (rel P) ∧ cone (rel P) = P

def total : Prop :=
  ∀ {G : Type u} [AddCommGroup G] (r : G → G → Prop), TranslationOrder r →
    ((∀ x y, r x y ∨ r y x) ↔ ∀ x, x ∈ cone r ∨ -x ∈ cone r)

def mapCriterion : Prop :=
  ∀ {G : Type u} {H : Type v} [AddCommGroup G] [AddCommGroup H]
    (r : G → G → Prop) (s : H → H → Prop), TranslationOrder r → TranslationOrder s →
    ∀ f : G →+ H, ((∀ x y, r x y → s (f x) (f y)) ↔
      ∀ x, x ∈ cone r → f x ∈ cone s)

def mulFromOrder : Prop := GroupCones.Specs.fromOrder.{u}
def mulFromCone : Prop := GroupCones.Specs.fromCone.{u}
def mulTotal : Prop := GroupCones.Specs.total.{u}

end Specs
end JointFoundations.FND07.C05_01

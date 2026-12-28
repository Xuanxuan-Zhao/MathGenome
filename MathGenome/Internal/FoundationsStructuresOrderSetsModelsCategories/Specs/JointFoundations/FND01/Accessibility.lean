import Mathlib.Data.Set.Defs

namespace JointFoundations.FND01

universe u
variable {A : Type u} (R : A → A → Prop)

/-- The predecessor rule for an R-inductive subset (FND01-C04-02). -/
def IsInductiveSet (S : Set A) : Prop :=
  ∀ x : A, (∀ y : A, R y x → y ∈ S) → x ∈ S

/-- The intersection of all R-inductive subsets, expressed by its membership rule. -/
def accessibleSet : Set A :=
  {x | ∀ S : Set A, IsInductiveSet R S → x ∈ S}

namespace Specs

def accessibleSet_isInductive : Prop :=
  ∀ {A : Type u} (R : A → A → Prop), IsInductiveSet R (accessibleSet R)

def mem_accessibleSet_iff_acc : Prop :=
  ∀ {A : Type u} (R : A → A → Prop) (x : A), x ∈ accessibleSet R ↔ Acc R x

def all_accessible_iff_wellFounded : Prop :=
  ∀ {A : Type u} (R : A → A → Prop), (∀ x, x ∈ accessibleSet R) ↔ WellFounded R

end Specs
end JointFoundations.FND01

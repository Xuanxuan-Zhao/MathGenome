import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.WayBelow
import Mathlib.Order.Hom.Basic

universe u
namespace Specs.JointFoundations.FND07

def IsRoundedIdeal {P : Type u} [PartialOrder P] (B I : Set P) : Prop :=
  I ⊆ B ∧ I.Nonempty ∧
  (∀ a ∈ B, ∀ b ∈ I, WayBelow a b → a ∈ I) ∧
  ∀ a ∈ I, ∀ b ∈ I, ∃ c ∈ I, WayBelow a c ∧ WayBelow b c

abbrev RoundedIdeal {P : Type u} [PartialOrder P] (B : Set P) :=
  {I : Set P // IsRoundedIdeal B I}

def IsRoundedIdealType := ∀ {P : Type u} [PartialOrder P], Set P → Set P → Prop
def RoundedIdealType := ∀ {P : Type u} [PartialOrder P], Set P → Type u


def roundedIdeal_unionType : Prop := ∀ {P : Type u} [PartialOrder P] {B : Set P},
  ∀ D : Set (RoundedIdeal B), Dir D →
    ∃ J : RoundedIdeal B, J.val = {a | ∃ I ∈ D, a ∈ I.val} ∧ IsJoin D J

def roundedIdeal_dcpoType : Prop := ∀ {P : Type u} [PartialOrder P] {B : Set P}, IsDcpo (RoundedIdeal B)

def roundedIdeal_dirType : Prop := ∀ {P : Type u} [PartialOrder P] {B : Set P},
  IsDcpo P → ∀ I : RoundedIdeal B, Dir I.val

def basisBelow_roundedType : Prop := ∀ {P : Type u} [PartialOrder P] {B : Set P},
  IsDcpoBasis B → ∀ x : P, IsRoundedIdeal B (basisBelow B x)

def roundedIdeal_reconstructionType : Prop := ∀ {P : Type u} [PartialOrder P] {B : Set P},
  IsDcpoBasis B → ∃ e : P ≃o RoundedIdeal B,
    (∀ x, (e x).val = basisBelow B x) ∧
    (∀ I, IsJoin I.val (e.symm I)) ∧
    ∀ I : RoundedIdeal B, Dir (e '' I.val) ∧ IsJoin (e '' I.val) I ∧
      I.val = {a | ∃ b ∈ I.val, a ∈ basisBelow B b}

end Specs.JointFoundations.FND07

import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.C01_02

open CategoryTheory
namespace Specs.JointFoundations.FND08

universe v u v' u'

/-- The quasi-inverse data impose no triangle identity. Choice is available
in the universe of the target objects, as in the FND-08 conventions. -/
def hasQuasiInverse_iff : Prop :=
  ∀ {A : Type u} [Category.{v} A] {B : Type u'} [Category.{v'} B] (F : A ⥤ B),
    HasQuasiInverse F ↔ IsFull F ∧ IsFaithful F ∧ IsEssSurj F

def fullyFaithful_reflects_iso : Prop :=
  ∀ {A : Type u} [Category.{v} A] {B : Type u'} [Category.{v'} B] (F : A ⥤ B),
    IsFull F → IsFaithful F → ∀ {X Y : A} (f : X ⟶ Y), IsIso (F.map f) → IsIso f

end Specs.JointFoundations.FND08

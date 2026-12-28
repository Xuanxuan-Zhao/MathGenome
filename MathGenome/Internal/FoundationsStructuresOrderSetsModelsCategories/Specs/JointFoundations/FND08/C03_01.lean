import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.C01_02
import Mathlib.CategoryTheory.Category.GaloisConnection

open CategoryTheory
namespace Specs.JointFoundations.FND08
universe u v w z

-- CoreHomEquiv records left naturality of the inverse and right naturality
-- of the forward bijection. Adjunction records the two triangle equations.
def adjunction_presentations : Prop :=
  ∀ {A : Type u} [Category.{v} A] {B : Type w} [Category.{z} B]
    (F : A ⥤ B) (U : B ⥤ A),
    ∃ e : (F ⊣ U) ≃ Adjunction.CoreHomEquiv F U,
      (∀ a, (e a).homEquiv = a.homEquiv) ∧
      (∀ h, e.symm h = Adjunction.mkOfHomEquiv h)

def adjunction_formulas : Prop :=
  ∀ {A : Type u} [Category.{v} A] {B : Type w} [Category.{z} B]
    {F : A ⥤ B} {U : B ⥤ A} (a : F ⊣ U),
    (∀ X Y (f : F.obj X ⟶ Y), a.homEquiv X Y f = a.unit.app X ≫ U.map f) ∧
    (∀ X Y (g : X ⟶ U.obj Y), (a.homEquiv X Y).symm g = F.map g ≫ a.counit.app Y) ∧
    (∀ X, a.homEquiv X (F.obj X) (𝟙 _) = a.unit.app X) ∧
    (∀ Y, (a.homEquiv (U.obj Y) Y).symm (𝟙 _) = a.counit.app Y)

def adjunction_representations : Prop :=
  ∀ {A : Type u} [Category.{v} A] {B : Type w} [Category.{z} B]
    {F : A ⥤ B} {U : B ⥤ A} (a : F ⊣ U),
    (∀ X, ∃ c : (U ⋙ coyoneda.obj (Opposite.op X)).CorepresentableBy (F.obj X),
      ∀ Y, c.homEquiv (Y := Y) = a.homEquiv X Y) ∧
    (∀ Y, ∃ r : (F.op ⋙ yoneda.obj Y).RepresentableBy (U.obj Y),
      ∀ X, r.homEquiv (X := X) = (a.homEquiv X Y).symm)

def preorder_adjunction : Prop :=
  ∀ {P : Type u} {Q : Type w} [Preorder P] [Preorder Q],
    (∀ (F : P ⥤ Q) (U : Q ⥤ P), Nonempty (F ⊣ U) ↔ GaloisConnection F.obj U.obj) ∧
    (∀ (l : P → Q) (r : Q → P), GaloisConnection l r ↔
      ∃ (F : P ⥤ Q) (U : Q ⥤ P), F.obj = l ∧ U.obj = r ∧ Nonempty (F ⊣ U))

end Specs.JointFoundations.FND08

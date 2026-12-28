import Mathlib.CategoryTheory.Localization.CalculusOfFractions

open CategoryTheory
namespace Specs.JointFoundations.FND08.C05_02

universe u

def leftRoofs : Prop :=
  ∀ {C : Type u} [SmallCategory C] (W : MorphismProperty C) [W.IsMultiplicative],
    (∀ {Y A B : C} (s : Y ⟶ A) (g : Y ⟶ B), W s →
      ∃ (Z : C) (a : A ⟶ Z) (b : B ⟶ Z), W b ∧ s ≫ a = g ≫ b) →
    (∀ {D A B : C} (f g : A ⟶ B) (s : D ⟶ A), W s → s ≫ f = s ≫ g →
      ∃ (Z : C) (t : B ⟶ Z), W t ∧ f ≫ t = g ≫ t) →
    ∀ X Y : C,
      (∀ h : W.Q.obj X ⟶ W.Q.obj Y, ∃ r : W.LeftFraction X Y, h = r.map W.Q W.Q_inverts) ∧
      (∀ r p : W.LeftFraction X Y, r.map W.Q W.Q_inverts = p.map W.Q W.Q_inverts ↔
        ∃ (Z : C) (a : r.Y' ⟶ Z) (b : p.Y' ⟶ Z),
          r.s ≫ a = p.s ≫ b ∧ W (r.s ≫ a) ∧ r.f ≫ a = p.f ≫ b)

def rightRoofs : Prop :=
  ∀ {C : Type u} [SmallCategory C] (W : MorphismProperty C) [W.IsMultiplicative],
    (∀ {Y A B : C} (s : A ⟶ Y) (g : B ⟶ Y), W s →
      ∃ (Z : C) (a : Z ⟶ A) (b : Z ⟶ B), W b ∧ a ≫ s = b ≫ g) →
    (∀ {D A B : C} (f g : A ⟶ B) (s : B ⟶ D), W s → f ≫ s = g ≫ s →
      ∃ (Z : C) (t : Z ⟶ A), W t ∧ t ≫ f = t ≫ g) →
    ∀ X Y : C,
      (∀ h : W.Q.obj X ⟶ W.Q.obj Y, ∃ r : W.RightFraction X Y, h = r.map W.Q W.Q_inverts) ∧
      (∀ r p : W.RightFraction X Y, r.map W.Q W.Q_inverts = p.map W.Q W.Q_inverts ↔
        ∃ (Z : C) (a : Z ⟶ r.X') (b : Z ⟶ p.X'),
          a ≫ r.s = b ≫ p.s ∧ W (a ≫ r.s) ∧ a ≫ r.f = b ≫ p.f)

end Specs.JointFoundations.FND08.C05_02

import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.C05_02

open CategoryTheory
namespace JointFoundations.FND08.C05_02

universe u

theorem leftRoofs : Specs.JointFoundations.FND08.C05_02.leftRoofs.{u} := by
  intro C _ W _ square cancel X Y
  let : W.HasLeftCalculusOfFractions := {
    exists_leftFraction _ _ r := by
      obtain ⟨Z, a, b, hb, e⟩ := square r.s r.f r.hs
      exact ⟨⟨a, b, hb⟩, e.symm⟩
    ext _ _ _ f g s hs e := by
      obtain ⟨Z, t, ht, h⟩ := cancel f g s hs e
      exact ⟨Z, t, ht, h⟩ }
  refine ⟨fun h => Localization.exists_leftFraction W.Q W h, ?_⟩
  intro r p
  refine (MorphismProperty.LeftFraction.map_eq_iff W.Q W r p).trans ?_
  constructor
  · rintro ⟨Z, a, b, den, num, hw⟩
    exact ⟨Z, a, b, den, hw, num⟩
  · rintro ⟨Z, a, b, den, hw, num⟩
    exact ⟨Z, a, b, den, num, hw⟩

theorem rightRoofs : Specs.JointFoundations.FND08.C05_02.rightRoofs.{u} := by
  intro C _ W _ square cancel X Y
  let : W.HasRightCalculusOfFractions := {
    exists_rightFraction _ _ r := by
      obtain ⟨Z, a, b, hb, e⟩ := square r.s r.f r.hs
      exact ⟨⟨b, hb, a⟩, e.symm⟩
    ext _ _ _ f g s hs e := by
      obtain ⟨Z, t, ht, h⟩ := cancel f g s hs e
      exact ⟨Z, t, ht, h⟩ }
  refine ⟨fun h => Localization.exists_rightFraction W.Q W h, ?_⟩
  intro r p
  refine (MorphismProperty.RightFraction.map_eq_iff W.Q W r p).trans ?_
  constructor
  · rintro ⟨Z, a, b, den, num, hw⟩
    exact ⟨Z, a, b, den, hw, num⟩
  · rintro ⟨Z, a, b, den, hw, num⟩
    exact ⟨Z, a, b, den, num, hw⟩

end JointFoundations.FND08.C05_02

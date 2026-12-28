import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.Frames

open CategoryTheory

universe u

namespace JointFoundations.FND07.Frames

/-- The join of all solutions of the meet inequality. -/
noncomputable def implication {L : Type u} [Order.Frame L] (a b : L) : L :=
  sSup {c : L | a ⊓ c ≤ b}

/-- A point evaluates elements of the frame in the two-element frame. -/
abbrev Point (L : Type u) [Order.Frame L] := FrameHom L Prop

theorem truthCases (p : Prop) : p = ⊥ ∨ p = ⊤ := by
  by_cases h : p
  · exact Or.inr (propext (iff_true_intro h))
  · exact Or.inl (propext (iff_false_intro h))

/-- Points at which the given element evaluates to true. -/
def sigma {L : Type u} [Order.Frame L] (a : L) : Set (Point L) :=
  {p | p a}

/-- The evaluation subsets distinguish all elements of the frame. -/
def Spatial (L : Type u) [Order.Frame L] : Prop :=
  Function.Injective (sigma (L := L))

/-- Opens with inverse image, viewed covariantly in locales. -/
noncomputable abbrev omega : TopCat.{u} ⥤ Locale.{u} := topToLocale

end JointFoundations.FND07.Frames

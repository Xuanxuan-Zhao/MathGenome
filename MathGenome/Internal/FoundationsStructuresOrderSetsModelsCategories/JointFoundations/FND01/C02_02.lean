import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.C02_02

namespace JointFoundations.FND01.C02_02

universe u v
variable {X : Type u} {Y : Type v}

theorem projection_surjective (s : Setoid X) :
    Function.Surjective (Quotient.mk s) := by
  intro z
  exact Quotient.inductionOn z (fun x => ⟨x, rfl⟩)

theorem projection_eq_iff (s : Setoid X) (x y : X) :
    Quotient.mk s x = Quotient.mk s y ↔ s.r x y :=
  ⟨Quotient.exact, Quotient.sound⟩

private theorem agree_on_classes (s : Setoid X) {g h : Quotient s → Y}
    (e : g ∘ Quotient.mk s = h ∘ Quotient.mk s) : g = h := by
  funext z
  obtain ⟨x, rfl⟩ := projection_surjective s z
  exact congrFun e x

theorem unique_factor_iff (s : Setoid X) (f : X → Y) :
    (∃! g : Quotient s → Y, g ∘ Quotient.mk s = f) ↔
      ∀ x y : X, s.r x y → f x = f y := by
  constructor
  · rintro ⟨g, rfl, _⟩ x y h
    exact congrArg g ((projection_eq_iff s x y).mpr h)
  · intro hf
    refine ⟨Quotient.lift f hf, rfl, ?_⟩
    intro g hg
    exact agree_on_classes s hg

theorem precomp_bijective (s : Setoid X) (Y : Type v) :
    Function.Bijective (fun g : Quotient s → Y =>
      (⟨g ∘ Quotient.mk s, fun _ _ h => congrArg g (Quotient.sound h)⟩ :
        {f : X → Y // ∀ x y : X, s.r x y → f x = f y})) := by
  constructor
  · intro g h e
    exact agree_on_classes s (congrArg Subtype.val e)
  · intro f
    obtain ⟨g, hg, _⟩ := (unique_factor_iff s f.val).mpr f.property
    exact ⟨g, Subtype.ext hg⟩

end JointFoundations.FND01.C02_02

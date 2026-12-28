import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND01.Accessibility

namespace JointFoundations.FND01

universe u v

theorem all_accessible_iff_induction {A : Type u} (R : A → A → Prop) :
    (∀ x, x ∈ accessibleSet R) ↔
      ∀ P : A → Prop, (∀ x, (∀ y, R y x → P y) → P x) → ∀ x, P x := by
  constructor
  · exact fun h P step x => h x {y | P y} step
  · exact fun h => h (fun x => x ∈ accessibleSet R) (accessibleSet_isInductive R)

theorem induction_iff_minimal {A : Type u} (R : A → A → Prop) :
    (∀ P : A → Prop, (∀ x, (∀ y, R y x → P y) → P x) → ∀ x, P x) ↔
      ∀ U : Set A, U.Nonempty → ∃ x ∈ U, ∀ y, R y x → y ∉ U := by
  constructor
  · intro ind U hU
    obtain ⟨a, ha⟩ := hU
    apply Classical.byContradiction
    intro noneMinimal
    have outside : ∀ x, x ∉ U :=
      ind (fun x => x ∉ U) fun x ih hx => noneMinimal ⟨x, hx, ih⟩
    exact outside a ha
  · intro minimal P step a
    apply Classical.byContradiction
    intro ha
    obtain ⟨x, hx, hmin⟩ := minimal {y | ¬ P y} ⟨a, ha⟩
    exact hx (step x fun y hy => Classical.byContradiction (hmin y hy))

theorem wellFounded_of_predecessor_map {A : Type u} {B : Type v}
    (R : A → A → Prop) (S : B → B → Prop) (f : B → A)
    (pres : ∀ y x, S y x → R (f y) (f x)) (h : WellFounded R) : WellFounded S :=
  Subrelation.wf (fun {y x} => pres y x) (InvImage.wf f h)

theorem wellFounded_of_subrelation {A : Type u} (R S : A → A → Prop)
    (sub : ∀ y x, S y x → R y x) (h : WellFounded R) : WellFounded S :=
  wellFounded_of_predecessor_map R S id sub h

end JointFoundations.FND01

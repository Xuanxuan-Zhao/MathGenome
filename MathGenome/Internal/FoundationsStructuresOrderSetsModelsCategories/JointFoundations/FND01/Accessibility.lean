import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.Accessibility

namespace JointFoundations.FND01

universe u
variable {A : Type u} (R : A → A → Prop)

theorem accessibleSet_isInductive : IsInductiveSet R (accessibleSet R) := by
  intro x hx S hS
  exact hS x fun y hy => hx y hy S hS

theorem mem_accessibleSet_iff_acc (x : A) : x ∈ accessibleSet R ↔ Acc R x := by
  constructor
  · intro hx
    exact hx {y | Acc R y} (fun y h => Acc.intro y h)
  · intro hx
    induction hx with
    | intro y _ ih => exact accessibleSet_isInductive R y ih

theorem all_accessible_iff_wellFounded :
    (∀ x, x ∈ accessibleSet R) ↔ WellFounded R := by
  constructor
  · exact fun h => WellFounded.intro fun x => (mem_accessibleSet_iff_acc R x).mp (h x)
  · exact fun h x => (mem_accessibleSet_iff_acc R x).mpr (h.apply x)

end JointFoundations.FND01

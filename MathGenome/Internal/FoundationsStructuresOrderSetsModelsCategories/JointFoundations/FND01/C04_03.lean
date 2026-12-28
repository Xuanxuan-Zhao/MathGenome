import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND01.Accessibility
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.C04_03

namespace JointFoundations.FND01

universe u v

/-- A step on predecessor assignments determines a unique dependent function. -/
theorem existsUnique_wellFoundedRecursion {A : Type u} (R : A → A → Prop)
    (h : ∀ x, x ∈ accessibleSet R) (B : A → Type v)
    (Φ : (x : A) → ((y : {y // R y x}) → B y.val) → B x) :
    ∃! f : (x : A) → B x, ∀ x, f x = Φ x (fun y => f y.val) := by
  have wf := (all_accessible_iff_wellFounded R).mp h
  let step : (x : A) → ((y : A) → R y x → B y) → B x :=
    fun x values => Φ x (fun y => values y.val y.property)
  let f : (x : A) → B x := wf.fix (C := B) step
  have hf : ∀ x, f x = Φ x (fun y => f y.val) :=
    fun x => wf.fix_eq (C := B) step x
  refine ⟨f, hf, ?_⟩
  intro g hg
  funext x
  induction x using wf.induction with
  | h x ih =>
    exact (hg x).trans ((congrArg (Φ x) (funext fun y => ih y.val y.property)).trans
      (hf x).symm)

end JointFoundations.FND01

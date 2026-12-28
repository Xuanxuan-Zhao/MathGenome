import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.ClosureFormula
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Membership

open FirstOrder.Language
universe w
namespace JointFoundations.FND02

abbrev transitiveSet := @Core.transitiveSet
abbrev TC := @Core.TC
abbrev closureGraph := @Core.closureGraph
noncomputable abbrev tc := @Core.tc

variable {M : Type w} [Nonempty M] (E : M → M → Prop)

theorem TCClause {α : Type} (s : α → M) (a b : α) :
    let sub := fun x y : M => ∀ z, E z x → E z y
    let tr := fun x : M => ∀ y, E y x → sub y x
    satisfies E (TC a b) s ↔
      (tr (s b) ∧ sub (s a) (s b)) ∧ ∀ c, (tr c ∧ sub (s a) c) → sub (s b) c := by
  let _ := Core.interpret E
  have atom {β : Type} (t : β → M) (x y : β) :
      Formula.Realize (Core.mem x y) t ↔ E (t x) (t y) := memClause E t x y
  simp only [satisfies, Core.satisfies, TC, Core.TC, Core.transitiveSet, Core.subset,
    Core.ball, Formula.realize_inf, univClause, Formula.realize_imp, atom, Option.elim]

theorem tc_spec (a : M) (h : ∃! b, closureGraph E a b) :
    closureGraph E a (tc E a h) :=
  h.exists.choose_spec

end JointFoundations.FND02

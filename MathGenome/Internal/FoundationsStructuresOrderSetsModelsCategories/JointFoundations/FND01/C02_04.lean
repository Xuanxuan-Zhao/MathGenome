import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.C02_04
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND01.C02_03

namespace JointFoundations.FND01.C02_04

universe u v w
variable {X : Type u} {Q : Type v} {P : Type w}

theorem comparison_iff (q : X → Q) (r : X → P)
    (hq : Function.Surjective q) (hr : Function.Surjective r) :
    (∃ e : Q ≃ P, e ∘ q = r) ↔ ∀ x y : X, q x = q y ↔ r x = r y := by
  constructor
  · rintro ⟨e, rfl⟩ x y
    exact e.injective.eq_iff.symm
  · intro h
    let a := Setoid.quotientKerEquivOfSurjective q hq
    let b := Setoid.quotientKerEquivOfSurjective r hr
    let c : Quotient (Setoid.ker q) ≃ Quotient (Setoid.ker r) :=
      Quotient.congrRight h
    refine ⟨a.symm.trans (c.trans b), funext fun x => ?_⟩
    change b (c (a.symm (a (Quotient.mk (Setoid.ker q) x)))) = r x
    rw [a.symm_apply_apply]
    rfl

theorem comparison_unique (q : X → Q) (r : X → P)
    (hq : Function.Surjective q) (e f : Q ≃ P)
    (he : e ∘ q = r) (hf : f ∘ q = r) : e = f := by
  apply Equiv.ext
  intro y
  obtain ⟨x, rfl⟩ := hq y
  exact congrFun (he.trans hf.symm) x

end JointFoundations.FND01.C02_04

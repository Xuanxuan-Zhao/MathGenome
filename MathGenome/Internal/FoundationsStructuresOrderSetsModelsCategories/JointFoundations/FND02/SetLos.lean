import Mathlib.ModelTheory.Ultraproducts

open FirstOrder Filter
universe i u v w b

namespace JointFoundations.FND02

variable {I : Type i} [Nonempty I] (U : Ultrafilter I) {L : Language.{u,v}}
  {M : I → Type w} [∀ a, L.Structure (M a)] [∀ a, Nonempty (M a)]
  {β : Type b}

/-- Łoś's theorem for set structures, with the truth set written explicitly. -/
theorem setLos (φ : L.Formula β) (x : β → ∀ a, M a) :
    (φ.Realize fun j => (x j : (U : Filter I).Product M)) ↔
      {a | φ.Realize fun j => x j a} ∈ U :=
  Language.Ultraproduct.realize_formula_cast (u := U) φ x

/-- Choose representatives once for the whole assignment, independently of the formula. -/
theorem setLosTuple (y : β → (U : Filter I).Product M) :
    ∃ x : β → ∀ a, M a, (∀ j, (x j : (U : Filter I).Product M) = y j) ∧
      ∀ φ : L.Formula β, φ.Realize y ↔ {a | φ.Realize fun j => x j a} ∈ U := by
  let x : β → ∀ a, M a := fun j => Quotient.out (y j)
  have hx : ∀ j, (x j : (U : Filter I).Product M) = y j :=
    fun j => Quotient.out_eq (y j)
  refine ⟨x, hx, fun φ => ?_⟩
  rw [← funext hx]
  exact setLos U φ x

end JointFoundations.FND02

import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Finsupp.LSum

/-! Auxiliary Result S01 for free left modules over an arbitrary unital ring. -/

namespace UniversalAlgebra.FreeModules

universe u v w

theorem coordinatewise_operations
    (R : Type u) (X : Type v) [Ring R] (a b : X →₀ R) (r : R) (x : X) :
    (0 : X →₀ R) x = 0 ∧
    (a + b) x = a x + b x ∧
    (-a) x = -(a x) ∧
    (r • a) x = r * a x :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem standard_basis (R : Type u) (X : Type v) [Ring R] :
    ∃ basis : Module.Basis X R (X →₀ R), ∀ x, basis x = Finsupp.single x 1 :=
  ⟨Module.Basis.ofRepr (LinearEquiv.refl R (X →₀ R)), fun _ => rfl⟩

variable {R : Type u} {X : Type v} {M : Type w} [Ring R] [AddCommGroup M] [Module R M]

private theorem eq_lift_of_agrees (assignment : X → M) (f : (X →₀ R) →ₗ[R] M)
    (agrees : ∀ x, f (Finsupp.single x 1) = assignment x) :
    f = Finsupp.lift M R X assignment := by
  apply (Finsupp.lift M R X).symm.injective
  rw [AddEquiv.symm_apply_apply]
  funext x
  exact agrees x

theorem unique_extension (R : Type u) (X : Type v) (M : Type w)
    [Ring R] [AddCommGroup M] [Module R M] (assignment : X → M) :
    ∃! f : (X →₀ R) →ₗ[R] M, ∀ x, f (Finsupp.single x 1) = assignment x := by
  refine ⟨Finsupp.lift M R X assignment, ?_, eq_lift_of_agrees assignment⟩
  intro x
  simpa only [Finsupp.lift_symm_apply] using
    congrFun ((Finsupp.lift M R X).symm_apply_apply assignment) x

theorem extension_formula (R : Type u) (X : Type v) (M : Type w)
    [Ring R] [AddCommGroup M] [Module R M] (assignment : X → M)
    (f : (X →₀ R) →ₗ[R] M) (agrees : ∀ x, f (Finsupp.single x 1) = assignment x)
    (c : X →₀ R) : f c = ∑ x ∈ c.support, c x • assignment x := by
  rw [eq_lift_of_agrees assignment f agrees]
  exact Finsupp.lift_apply M R X assignment c

theorem empty_generators (R : Type u) (X : Type v) [Ring R] [IsEmpty X] (c : X →₀ R) :
    c = 0 :=
  Subsingleton.elim _ _

end UniversalAlgebra.FreeModules

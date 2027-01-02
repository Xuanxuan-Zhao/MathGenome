import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Normed.Operator.Basic

/-! AN-10, Definition 3.1. The complex order makes nonnegative values real. -/
namespace IndexGeometry.AN10.C03.States.Spec
open scoped ComplexOrder
universe u

def IsPositiveFunctionalType := ∀ (A : Type u) [NonUnitalCStarAlgebra A],
  (A →L[ℂ] ℂ) → Prop
abbrev IsPositiveFunctional : IsPositiveFunctionalType.{u} :=
  fun A _ φ => ∀ a : A, 0 ≤ φ (star a * a)

def IsStateType := ∀ (A : Type u) [NonUnitalCStarAlgebra A],
  (A →L[ℂ] ℂ) → Prop
abbrev IsState : IsStateType.{u} :=
  fun A _ φ => IsPositiveFunctional A φ ∧ ‖φ‖ = 1

def IsFaithfulType := ∀ (A : Type u) [NonUnitalCStarAlgebra A],
  (A →L[ℂ] ℂ) → Prop
abbrev IsFaithful : IsFaithfulType.{u} :=
  fun A _ φ => IsPositiveFunctional A φ ∧ ∀ a : A, φ (star a * a) = 0 → a = 0

def stateSpaceType := ∀ (A : Type u) [NonUnitalCStarAlgebra A],
  Set (A →L[ℂ] ℂ)
abbrev stateSpace : stateSpaceType.{u} :=
  fun A _ => {φ | IsState A φ}

def IsPureStateType := ∀ (A : Type u) [NonUnitalCStarAlgebra A],
  (A →L[ℂ] ℂ) → Prop
abbrev IsPureState : IsPureStateType.{u} :=
  fun A _ φ => φ ∈ Set.extremePoints ℝ (stateSpace A)

end IndexGeometry.AN10.C03.States.Spec

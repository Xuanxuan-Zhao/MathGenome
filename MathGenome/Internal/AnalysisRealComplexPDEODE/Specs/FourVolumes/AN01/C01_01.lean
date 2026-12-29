import Mathlib.Algebra.Order.Archimedean.Real.Basic

namespace Specs.FourVolumes.AN01

def realSupremumBounds : Prop :=
  ∀ A : Set ℝ, A.Nonempty → BddAbove A →
    IsLUB A (sSup A) ∧
    ∀ ε : ℝ, 0 < ε → ∃ a ∈ A, sSup A - ε < a ∧ a ≤ sSup A

def realInfimumBounds : Prop :=
  ∀ A : Set ℝ, A.Nonempty → BddBelow A →
    IsGLB A (sInf A) ∧
    sInf A = -sSup ((fun x : ℝ => -x) '' A) ∧
    ∀ ε : ℝ, 0 < ε → ∃ a ∈ A, sInf A ≤ a ∧ a < sInf A + ε

end Specs.FourVolumes.AN01

import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Padic
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.DiscreteHensel
import Mathlib.Algebra.QuadraticAlgebra.Basic

noncomputable section
namespace JointFoundations.FND03.Mixed
open Valued

abbrev K (c : ℚ_[3]) := QuadraticAlgebra ℚ_[3] c 0

/-- Integer coordinates on the half-integer group, so n represents n/2. -/
def weight {c : ℚ_[3]} (x : K c) : WithTop ℤ :=
  min (Padic.addValuation x.re + Padic.addValuation x.re)
    (Padic.addValuation x.im + Padic.addValuation x.im + 1)

def complete {c : ℚ_[3]} : Prop :=
  ∀ s : ℕ → K c,
    (∀ g : ℤ, ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n →
      ↑g ≤ weight (s m - s n)) →
    ∃ x : K c, ∀ g : ℤ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ↑g ≤ weight (s n - x)

def exampleLaw : Prop :=
  ∀ c : ℚ_[3], c = 3 ∨ c = 6 →
    ∃ h : Fact (¬ IsSquare c),
    letI := h
    ∃ (A : ValuationSubring (K c)) (e : Gamma A ≃+o ℤ),
      (∀ x : K c, WithTop.map e (value A x) = weight x) ∧
      (∀ x y : K c, weight (x*y) = weight x + weight y) ∧
      (∀ x y : K c, min (weight x) (weight y) ≤ weight (x+y)) ∧
      weight (3 : K c) = 2 ∧
      complete (c := c) ∧ Henselian A ∧ Nonempty (Residue A ≃+* ZMod 3) ∧
      CharZero (K c) ∧ ((∃ x : K c, x^2 = 3) ↔ c = 3)

end JointFoundations.FND03.Mixed

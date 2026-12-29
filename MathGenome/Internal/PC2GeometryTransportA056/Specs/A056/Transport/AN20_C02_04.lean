import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

noncomputable section
namespace A056.FiniteTransport

variable {I J : Type} [Fintype I] [Fintype J]

def Probability (r : I → ℝ) : Prop := (∀ i, 0 ≤ r i) ∧ ∑ i, r i = 1

def Feasible (r : I → ℝ) (s : J → ℝ) (q : I → J → ℝ) : Prop :=
  (∀ i j, 0 ≤ q i j) ∧ (∀ i, ∑ j, q i j = r i) ∧ (∀ j, ∑ i, q i j = s j)

def cost (C q : I → J → ℝ) : ℝ := ∑ i, ∑ j, C i j * q i j

def value (r a : I → ℝ) (s b : J → ℝ) : ℝ :=
  (∑ i, r i * a i) + ∑ j, s j * b j

def dualValues (r : I → ℝ) (s : J → ℝ) (C : I → J → ℝ) : Set ℝ :=
  {v | ∃ a b, (∀ i j, a i + b j ≤ C i j) ∧ value r a s b = v}

namespace Specs

def minimum : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] {r : I → ℝ} {s : J → ℝ},
    Probability r → Probability s → ∀ C : I → J → ℝ,
      ∃ q, Feasible r s q ∧ ∀ p, Feasible r s p → cost C q ≤ cost C p

def weakDuality : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] {r : I → ℝ} {s : J → ℝ}
    {C q : I → J → ℝ} {a : I → ℝ} {b : J → ℝ},
    Feasible r s q → (∀ i j, a i + b j ≤ C i j) → value r a s b ≤ cost C q

def duality : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] {r : I → ℝ} {s : J → ℝ},
    Probability r → Probability s → ∀ C : I → J → ℝ,
      ∃ q, Feasible r s q ∧ (∀ p, Feasible r s p → cost C q ≤ cost C p) ∧
        IsLUB (dualValues r s C) (cost C q)

end Specs
end A056.FiniteTransport

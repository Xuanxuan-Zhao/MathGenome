import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Order.AbsoluteValue.Int

namespace JointGeometry.RationalReconstruction

abbrev Row := ℤ × ℤ
abbrev AdjacentRows := Row × Row

/-- One extended Euclidean step, with only the coefficient of `u` stored. -/
def euclidStep (p : AdjacentRows) : AdjacentRows :=
  (p.2, (p.1.1 % p.2.1, p.1.2 - (p.1.1 / p.2.1) * p.2.2))

/-- Run at most the given number of steps, returning as soon as the remainder is at most `A`. -/
def runEuclid (A : ℤ) : ℕ → AdjacentRows → AdjacentRows
  | 0, p => p
  | n + 1, p => if A < p.2.1 then runEuclid A n (euclidStep p) else p

def rowsAt (M A u : ℤ) (n : ℕ) : AdjacentRows :=
  runEuclid A n ((M, 0), (u, 1))

def determinant (p : AdjacentRows) : ℤ :=
  p.1.1 * p.2.2 - p.2.1 * p.1.2

def SpansLattice (M u : ℤ) (p : AdjacentRows) : Prop :=
  ∀ x y : ℤ, x ≡ u * y [ZMOD M] ↔
    ∃ d c : ℤ, x = d * p.1.1 + c * p.2.1 ∧ y = d * p.1.2 + c * p.2.2

abbrev StopRowsType := ℤ → ℤ → ℤ → AdjacentRows

/-- The fuel is the initial nonnegative remainder, and the loop exits early at the threshold. -/
def stopRowsSpec (M A u : ℤ) : AdjacentRows :=
  rowsAt M A u u.toNat

def AdjacentRowsSpec : Prop :=
  ∀ M A u : ℤ, 0 < A → A < M → 0 ≤ u → u < M →
    ∀ n : ℕ, let p := rowsAt M A u n
    0 ≤ p.2.1 ∧ p.2.1 < p.1.1 ∧ A < p.1.1 ∧
    SpansLattice M u p ∧ (determinant p = M ∨ determinant p = -M) ∧
    p.2.2 ≠ 0 ∧ (p.1.2 = 0 ↔ n = 0 ∨ u ≤ A) ∧
    (p.1.2 = 0 ∨ p.1.2 * p.2.2 < 0)

def FirstStopSpec : Prop :=
  ∀ M A u : ℤ, 0 < A → A < M → 0 ≤ u → u < M →
    ∃ n : ℕ, n ≤ u.toNat ∧ (∀ i < n, A < (rowsAt M A u i).2.1) ∧
      let p := rowsAt M A u n
      stopRowsSpec M A u = p ∧ 0 ≤ p.2.1 ∧ p.2.1 ≤ A ∧ A < p.1.1 ∧
      p.2.2 ≠ 0 ∧
      (∀ a b : ℤ, a ≡ u * b [ZMOD M] → |a| ≤ A → 0 < b → |p.2.2| ≤ b)

end JointGeometry.RationalReconstruction

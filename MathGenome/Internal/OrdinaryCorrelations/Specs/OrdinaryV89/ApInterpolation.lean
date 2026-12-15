import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Finset.Fin

namespace Specs.OrdinaryV89.ApInterpolation

open Polynomial
open scoped BigOperators

/-- A polynomial of degree at most `d` is determined by its values at `d + 1` distinct nodes. -/
def uniqueness : Prop :=
  ∀ {F : Type*} [Field F] {d : ℕ} {x : Fin (d + 1) → F} {P Q : F[X]},
    Function.Injective x → P.degree ≤ (d : WithBot ℕ) → Q.degree ≤ (d : WithBot ℕ) →
    (∀ i, P.eval (x i) = Q.eval (x i)) → P = Q

/-- Lagrange's polynomial identity with field division represented by scalar inverses. -/
def lagrangeFormula : Prop :=
  ∀ {F : Type*} [Field F] {d : ℕ} {x : Fin (d + 1) → F} {P : F[X]},
    Function.Injective x → P.degree ≤ (d : WithBot ℕ) →
    P = ∑ i : Fin (d + 1), C (P.eval (x i)) *
      ∏ j ∈ Finset.univ.erase i, C (x i - x j)⁻¹ * (X - C (x j))

/-- The determinant identity holds for every tuple of nodes, including repeated ones. -/
def vandermondeDeterminant : Prop :=
  ∀ {F : Type*} [Field F] {d : ℕ} (x : Fin (d + 1) → F),
    (Matrix.of fun i j : Fin (d + 1) => x i ^ (j : ℕ)).det =
      ∏ i : Fin (d + 1), ∏ j ∈ Finset.Ioi i, (x j - x i)

end Specs.OrdinaryV89.ApInterpolation

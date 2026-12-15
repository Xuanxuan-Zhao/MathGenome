import Mathlib.LinearAlgebra.Lagrange

namespace OrdinaryV89.ApInterpolation

open Polynomial
open scoped BigOperators

private theorem degree_lt_node_count {F : Type*} [Field F] {d : ℕ} {P : F[X]}
    (hP : P.degree ≤ (d : WithBot ℕ)) :
    P.degree < ((Finset.univ : Finset (Fin (d + 1))).card : WithBot ℕ) := by
  rw [Finset.card_univ, Fintype.card_fin, Nat.cast_withBot]
  exact hP.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self d))

/-- Values at `d + 1` distinct nodes determine a polynomial of degree at most `d`. -/
theorem uniqueness {F : Type*} [Field F] {d : ℕ} {x : Fin (d + 1) → F} {P Q : F[X]}
    (hx : Function.Injective x) (hP : P.degree ≤ (d : WithBot ℕ))
    (hQ : Q.degree ≤ (d : WithBot ℕ)) (hEval : ∀ i, P.eval (x i) = Q.eval (x i)) :
    P = Q := by
  have hx' : Set.InjOn x (Finset.univ : Finset (Fin (d + 1))) := hx.injOn
  have hValues : (fun i => P.eval (x i)) = (fun i => Q.eval (x i)) := funext hEval
  calc
    P = Lagrange.interpolate Finset.univ x (fun i => P.eval (x i)) :=
      Lagrange.eq_interpolate hx' (degree_lt_node_count hP)
    _ = Lagrange.interpolate Finset.univ x (fun i => Q.eval (x i)) :=
      congrArg (Lagrange.interpolate Finset.univ x) hValues
    _ = Q := (Lagrange.eq_interpolate hx' (degree_lt_node_count hQ)).symm

/-- Lagrange interpolation at `d + 1` distinct nodes over a field. -/
theorem lagrangeFormula {F : Type*} [Field F] {d : ℕ} {x : Fin (d + 1) → F} {P : F[X]}
    (hx : Function.Injective x) (hP : P.degree ≤ (d : WithBot ℕ)) :
    P = ∑ i : Fin (d + 1), C (P.eval (x i)) *
      ∏ j ∈ Finset.univ.erase i, C (x i - x j)⁻¹ * (X - C (x j)) := by
  have hx' : Set.InjOn x (Finset.univ : Finset (Fin (d + 1))) := hx.injOn
  simpa only [Lagrange.interpolate_apply, Lagrange.basis, Lagrange.basisDivisor] using
    Lagrange.eq_interpolate hx' (degree_lt_node_count hP)

/-- The Vandermonde determinant formula applies to all node tuples. -/
theorem vandermondeDeterminant {F : Type*} [Field F] {d : ℕ} (x : Fin (d + 1) → F) :
    (Matrix.of fun i j : Fin (d + 1) => x i ^ (j : ℕ)).det =
      ∏ i : Fin (d + 1), ∏ j ∈ Finset.Ioi i, (x j - x i) := by
  exact Matrix.det_vandermonde x

end OrdinaryV89.ApInterpolation

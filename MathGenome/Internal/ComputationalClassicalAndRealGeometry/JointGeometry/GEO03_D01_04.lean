import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_D01_04
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Tactic.Ring

namespace JointGeometry.GEO03_D01_04

open scoped BigOperators

theorem positiveIntegerSumFourSquares :
    Specs.JointGeometry.GEO03_D01_04.PositiveIntegerSumFourSquares := by
  intro q hq
  obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares q.toNat
  refine ⟨(a : ℤ), (b : ℤ), (c : ℤ), (d : ℤ), ?_⟩
  rw [← Int.toNat_of_nonneg hq.le]
  exact_mod_cast h

/-- The linear four-square product with the second factor fixed. -/
private def fourSquareProduct (y : Fin 4 → ℚ) :
    (Fin 4 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ) :=
  let p : Fin 4 → (Fin 4 → ℚ) →ₗ[ℚ] ℚ := LinearMap.proj
  LinearMap.pi ![
    y 0 • p 0 + y 1 • p 1 + y 2 • p 2 + y 3 • p 3,
    y 0 • p 1 - y 1 • p 0 - (y 3 • p 2 - y 2 • p 3),
    y 0 • p 2 - y 2 • p 0 - (y 1 • p 3 - y 3 • p 1),
    y 0 • p 3 - y 3 • p 0 - (y 2 • p 1 - y 1 • p 2)]

private def sumSquares (x : Fin 4 → ℚ) : ℚ :=
  ∑ i, x i ^ 2

private theorem sumSquares_expand (x : Fin 4 → ℚ) :
    sumSquares x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
  simp only [sumSquares, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change x 0 ^ 2 + (x 1 ^ 2 + (x 2 ^ 2 + x 3 ^ 2)) = _
  simp only [add_assoc]

private theorem sumSquares_fourSquareProduct (x y : Fin 4 → ℚ) :
    sumSquares (fourSquareProduct y x) = sumSquares y * sumSquares x := by
  simp only [sumSquares_expand]
  change
    (y 0 * x 0 + y 1 * x 1 + y 2 * x 2 + y 3 * x 3) ^ 2 +
    (y 0 * x 1 - y 1 * x 0 - (y 3 * x 2 - y 2 * x 3)) ^ 2 +
    (y 0 * x 2 - y 2 * x 0 - (y 1 * x 3 - y 3 * x 1)) ^ 2 +
    (y 0 * x 3 - y 3 * x 0 - (y 2 * x 1 - y 1 * x 2)) ^ 2 = _
  ring

private theorem sumSquares_eq_zero {x : Fin 4 → ℚ} (hx : sumSquares x = 0) : x = 0 := by
  funext i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (x j))).mp
    hx i (Finset.mem_univ i)
  exact eq_zero_of_pow_eq_zero hi

private theorem weightedSumSquares_constant (r : ℚ) (x : Fin 4 → ℚ) :
    QuadraticMap.weightedSumSquares ℚ (fun _ : Fin 4 => r) x = r * sumSquares x := by
  simp only [QuadraticMap.weightedSumSquares_apply, smul_eq_mul, sumSquares, pow_two,
    Finset.mul_sum]

theorem rationalFourDimensionalScaling :
    Specs.JointGeometry.GEO03_D01_04.RationalFourDimensionalScaling := by
  intro q hq
  obtain ⟨a, b, c, d, h⟩ := positiveIntegerSumFourSquares q hq
  let y : Fin 4 → ℚ := ![(a : ℚ), (b : ℚ), (c : ℚ), (d : ℚ)]
  have hy : sumSquares y = (q : ℚ) := by
    rw [sumSquares_expand]
    change (a : ℚ) ^ 2 + (b : ℚ) ^ 2 + (c : ℚ) ^ 2 + (d : ℚ) ^ 2 = (q : ℚ)
    exact_mod_cast h
  have hmul (x : Fin 4 → ℚ) : sumSquares (fourSquareProduct y x) = (q : ℚ) * sumSquares x := by
    rw [sumSquares_fourSquareProduct, hy]
  have hqRat : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  have hinj : Function.Injective (fourSquareProduct y) := by
    refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
    have hz := hmul x
    rw [hx, show sumSquares 0 = 0 by simp [sumSquares]] at hz
    exact sumSquares_eq_zero ((mul_eq_zero.mp hz.symm).resolve_left hqRat)
  refine ⟨QuadraticMap.IsometryEquiv.symm
    { toLinearEquiv := LinearEquiv.ofInjectiveEndo (fourSquareProduct y) hinj
      map_app' := fun x => ?_ }⟩
  change QuadraticMap.weightedSumSquares ℚ (fun _ : Fin 4 => (1 : ℚ))
      (fourSquareProduct y x) =
    QuadraticMap.weightedSumSquares ℚ (fun _ : Fin 4 => (q : ℚ)) x
  rw [weightedSumSquares_constant, one_mul, weightedSumSquares_constant, hmul]

end JointGeometry.GEO03_D01_04

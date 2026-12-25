import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_C03_05
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Generated
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Penalties
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_C03_06
import Mathlib.Tactic.Linarith

namespace JointGeometry.GEO13

open MvPolynomial
open scoped BigOperators

private theorem basicClosedSet_subset_ball_box {n k : ℕ}
    (g : Fin k → MvPolynomial (Fin n) ℝ) {B : ℝ}
    (hball : C B - (∑ j : Fin n, X j ^ 2) ∈ generatedQuadraticModule g) :
    basicClosedSet g ⊆ Set.pi Set.univ (fun _ => Set.Icc (-Real.sqrt B) (Real.sqrt B)) := by
  intro x hx j _
  have h := eval_nonneg_of_mem_generatedQuadraticModule g hx hball
  have hsum : (∑ i, x i ^ 2) ≤ B := by
    simpa only [map_sub, eval_C, map_sum, eval_pow, eval_X, sub_nonneg] using h
  have hcoord : x j ^ 2 ≤ ∑ i, x i ^ 2 :=
    Finset.single_le_sum (fun i _ => sq_nonneg (x i)) (Finset.mem_univ j)
  exact abs_le.mp (Real.abs_le_sqrt (hcoord.trans hsum))

/-- Strict positivity on the basic closed set gives a quadratic-module
certificate whenever the module contains a ball constraint. -/
theorem putinar : Specs.JointGeometry.GEO13.putinar := by
  intro n k g f hball hpos
  obtain ⟨B, hB, hball⟩ := hball
  by_contra hnot
  have hM : IsQuadraticModule (generatedQuadraticModule g) :=
    (generatedQuadraticModule_isLeast g).1.1
  obtain ⟨L, hLone, hL, hLf⟩ :=
    separating_states_and_coordinate_operators.1 _ hM hB hball f hnot
  obtain ⟨ε, c, hε, hc, b, hpen⟩ :=
    exists_polynomial_penalty g f B hB (basicClosedSet_subset_ball_box g hball) hpos
  let p : MvPolynomial (Fin n) ℝ := ∑ i, C c * (b i ^ 2 * g i)
  have hLp : 0 ≤ L p := by
    have hC : (C (Real.sqrt c) : MvPolynomial (Fin n) ℝ) ^ 2 = C c := by
      rw [← map_pow, Real.sq_sqrt hc]
    rw [show L p = ∑ i, L (C c * (b i ^ 2 * g i)) from map_sum L _ _]
    apply Finset.sum_nonneg
    intro i _
    rw [← hC]
    exact hL _ (hM.2.2 _
      (sumOfSquares_mul_mem_generatedQuadraticModule g i (sq_mem_sumOfSquares (b i))))
  have hbox : 0 ≤ L (f - p - C ε) := by
    apply state_nonneg_on_box _ hM hB hball L hLone hL
    intro x hx
    have hx' := hpen x (fun j _ => hx j)
    simpa only [p, map_sub, map_sum, eval_mul, eval_C, eval_pow, ← Finset.mul_sum,
      sub_nonneg] using hx'
  have hLε : L (C ε) = ε := by
    rw [C_eq_algebraMap, Algebra.algebraMap_eq_smul_one, map_smul, hLone, smul_eq_mul, mul_one]
  rw [map_sub, map_sub, hLε] at hbox
  linarith only [hbox, hLp, hLf, hε]

end JointGeometry.GEO13

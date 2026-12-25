import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_D03_03
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_D03_03_Extrapolate
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_D03_03_Markov

namespace JointGeometry

open Polynomial.Chebyshev MarkovBox Set

/-- Apply interval extrapolation in each of the two coordinates. -/
theorem squareExtrapolation (P : MvPolynomial (Fin 2) ℝ) (r : ℕ)
    (hP : P.totalDegree ≤ r) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    squareSupNorm b P ≤ ((T ℝ (r : ℤ)).eval (b / a)) ^ 2 * squareSupNorm a P := by
  let factor := (T ℝ (r : ℤ)).eval (b / a)
  have extrapolate (i : Fin 2) (x : Fin 2 → ℝ) (M : ℝ) (hx : x i ∈ Icc (-b) b)
      (hM : ∀ t ∈ Icc (-a) a, |MvPolynomial.eval (Function.update x i t) P| ≤ M) :
      |MvPolynomial.eval x P| ≤ factor * M := by
    have hs := polynomialExtrapolationOfBound
      ((coordinateSliceDegree P i x).trans hP) ha hab (abs_le.mpr hx)
      (fun t ht => by rw [eval_coordinateSlice]; exact hM t ht)
    simpa only [eval_coordinateSlice, Function.update_eq_self] using hs
  apply squareSupNorm_le (ha.le.trans hab)
  intro x hx
  have hx' := mem_square_iff.mp hx
  have hfirst (t : ℝ) (ht : t ∈ Icc (-a) a) :
      |MvPolynomial.eval (Function.update x (1 : Fin 2) t) P| ≤ factor * squareSupNorm a P := by
    apply extrapolate 0
    · simpa using hx' 0
    · intro s hs
      apply abs_eval_le_squareSupNorm
      apply mem_square_iff.mpr
      intro i
      fin_cases i
      · exact hs
      · simpa [Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide)] using ht
  calc
    _ ≤ factor * (factor * squareSupNorm a P) := extrapolate 1 x _ (hx' 1) hfirst
    _ = _ := by rw [pow_two, mul_assoc]

/-- The sharp interval Markov constant gives the absolute square bound with C = 1. -/
theorem squareSecondPartialBound : Specs.squareSecondPartialBoundSpec := by
  refine ⟨1, zero_lt_one, ?_⟩
  intro b hb r _ P hP i j
  simpa only [one_mul] using secondPartialMarkov b hb r P hP i j

theorem polynomialBoxEstimates : Specs.polynomialBoxEstimatesSpec := by
  exact ⟨chebyshevCosh, polynomialExtrapolation,
    (fun P r _ hP a b ha hab => squareExtrapolation P r hP a b ha hab),
    squareSecondPartialBound⟩

end JointGeometry

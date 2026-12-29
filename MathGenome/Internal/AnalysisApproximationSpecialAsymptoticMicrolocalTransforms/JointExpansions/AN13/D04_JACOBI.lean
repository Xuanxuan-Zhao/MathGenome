import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.JacobiSpectrum
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.D04_JACOBI

open MeasureTheory Polynomial Matrix NumAnalysis206.Quadrature
open NumAnalysis206.Quadrature.Specs NumAnalysis206.Approximation

namespace JointExpansions.AN13.Quadrature

theorem jacobi_christoffel : Spec.jacobiChristoffel := by
  refine ⟨jacobi_spectrum, ?_⟩
  intro μ _ n hn hm hs p hp π hπ x hx roots i
  have hG := (JointExpansions.AN13.Quadrature.gaussian_quadrature μ n hn hm hs).1
  have hw := gaussian_weights μ n hn hm hG π hπ x hx roots
  constructor
  · obtain ⟨_, _, _, _, _, orth, _⟩ := jacobi_spectrum μ n hn hm hs p hp π hπ x hx roots
    let s := ∑ j : Fin n, |(p j.val).eval (x i)| ^ 2
    have h : gaussianWeightValue μ x i * s = 1 := by
      have col := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A i i) orth
      simp only [Matrix.mul_apply, transpose_apply, one_apply_eq, evaluationMatrixValue,
        ← sq, mul_pow, Real.sq_sqrt (hw i).2.le] at col
      simpa only [s, Finset.mul_sum, sq_abs] using col
    have hs0 : s ≠ 0 := by
      intro hz
      simp [hz] at h
    rw [← one_div]
    exact (eq_div_iff hs0).mpr h
  constructor
  · refine ⟨cardinal Finset.univ x i, ?_, ?_, ?_⟩
    · apply natDegree_le_of_degree_le
      simpa using cardinal_degree Finset.univ x hx.injOn i (Finset.mem_univ i)
    · simpa using cardinal_eval Finset.univ x hx.injOn i (Finset.mem_univ i)
        i (Finset.mem_univ i)
    · simp only [sq_abs]
      exact (hw i).1.symm
  · rintro r ⟨P, hd, hi, rfl⟩
    have hd2 : (P ^ 2).natDegree ≤ 2 * n - 1 :=
      natDegree_pow_le.trans (by omega)
    have hex := gaussian_exactness μ n hn hm π hπ x hx roots (P ^ 2) hd2
    simp only [eval_pow] at hex
    simp only [sq_abs]
    rw [hex]
    have lower := Finset.single_le_sum
      (f := fun j => gaussianWeightValue μ x j * (P.eval (x j)) ^ 2)
      (fun j _ => mul_nonneg (hw j).2.le (sq_nonneg _)) (Finset.mem_univ i)
    simpa only [hi, one_pow, mul_one] using lower

end JointExpansions.AN13.Quadrature

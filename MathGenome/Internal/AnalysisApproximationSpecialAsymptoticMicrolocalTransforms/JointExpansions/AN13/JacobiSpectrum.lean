import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.D04_GAUSS
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.JacobiSpectrum
import MathGenome.Internal.NumericalAnalysis.NumAnalysis206.Quadrature.Jacobi

open MeasureTheory Polynomial Matrix NumAnalysis206.Quadrature
open NumAnalysis206.Quadrature.Specs

namespace JointExpansions.AN13.Quadrature

/-- Append the normalized Gaussian polynomial without changing any lower degree. -/
lemma extend_orthonormal_family (μ : Measure ℝ) [IsFiniteMeasure μ] (n : ℕ)
    (hm : FiniteMoment μ (2 * n)) (hG : (gramMatrix μ n).PosDef)
    (p : ℕ → ℝ[X]) (hp : IsOrthonormalPolynomialFamily μ (n - 1) p)
    (π : ℝ[X]) (hπ : IsMonicOrthogonal μ n π) :
    ∃ q : ℕ → ℝ[X], IsOrthonormalPolynomialFamily μ n q ∧
      (∀ i : Fin n, q i.val = p i.val) ∧
      q n = (Real.sqrt (∫ t : ℝ, (π.eval t)^2 ∂μ))⁻¹ • π := by
  let r := (Real.sqrt (∫ t : ℝ, (π.eval t)^2 ∂μ))⁻¹ • π
  let q := fun k => if k = n then r else p k
  have top : q n = r := if_pos rfl
  have low (i : ℕ) (hi : i < n) : q i = p i := if_neg hi.ne
  have hr := normalize_monic_orthogonal μ n n hm hG le_rfl hπ
  have rows (i : ℕ) (hi : i ≤ n) :
      (q i).natDegree = i ∧ 0 < (q i).leadingCoeff ∧
      ∀ a : ℝ[X], a.degree < i → ∫ t : ℝ, (q i).eval t * a.eval t ∂μ = 0 := by
    rcases hi.eq_or_lt with h | h
    · subst i
      rw [top]
      exact ⟨hr.1, hr.2.1, hr.2.2.1⟩
    rw [low i h]
    exact hp.1 i (by omega)
  have cross (i j : ℕ) (hi : i ≤ n) (h : j < i) :
      (∫ t : ℝ, (q i).eval t * (q j).eval t ∂μ) = 0 := by
    apply (rows i hi).2.2
    have hj := rows j (by omega)
    rw [degree_eq_natDegree (leadingCoeff_ne_zero.mp hj.2.1.ne'), hj.1]
    exact_mod_cast h
  refine ⟨q, ⟨rows, ?_⟩, fun i => low _ i.isLt, top⟩
  intro i hi j hj
  refine ⟨polynomial_products μ n hm (q i) (q j) (by
    rw [(rows i hi).1, (rows j hj).1]
    omega), ?_⟩
  split_ifs with h
  · subst j
    rcases hi.eq_or_lt with e | e
    · subst i
      rw [top]
      exact hr.2.2.2
    rw [low i e]
    simpa using (hp.2 i (by omega) i (by omega)).2
  rcases lt_or_gt_of_ne h with hlt | hgt
  · simpa only [mul_comm] using cross j i hj hlt
  exact cross i j hi hgt

theorem jacobi_spectrum : Spec.jacobiSpectrum := by
  intro μ _ n hn hm hs p hp π hπ x hx roots
  have hG := (JointExpansions.AN13.Quadrature.gaussian_quadrature μ n hn hm hs).1
  obtain ⟨q, hq, low, _⟩ := extend_orthonormal_family μ n hm hG p hp π hπ
  have J : jacobiMatrixValue μ n p = jacobiMatrixValue μ n q := by
    ext i j
    simp only [jacobiMatrixValue, low]
  have U : evaluationMatrixValue μ p x = evaluationMatrixValue μ q x := by
    ext i j
    simp only [evaluationMatrixValue, low]
  dsimp only
  rw [J, U]
  obtain ⟨symm, tri, _, sub⟩ := jacobi_structure μ n hn hm hG q hq
  obtain ⟨left, right, diag⟩ := jacobi_evaluation μ n hn hm hG q hq π hπ x hx roots
  refine ⟨?_, symm, tri, fun i j h => (sub i j h).2, left, right, diag,
    jacobi_eigenvalues μ n hn hm hG q hq π hπ x hx roots,
    jacobi_weights μ n hn hm hG q hq π hπ x hx roots⟩
  intro c i
  simpa only [low] using jacobi_projection μ n hm q hq c i

end JointExpansions.AN13.Quadrature

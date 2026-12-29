import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.MonicRecursion
import MathGenome.Internal.NumericalAnalysis.NumAnalysis206.Quadrature.Gaussian
import MathGenome.Internal.NumericalAnalysis.NumAnalysis206.Quadrature.OrthonormalRecurrence
import Mathlib.Tactic.FieldSimp

open MeasureTheory Polynomial NumAnalysis206.Quadrature
namespace JointExpansions.AN14

private lemma rescale_step (u v w : ℝ[X]) (a d e b : ℝ)
    (ha : a ≠ 0) (hd : d ≠ 0) (he : e ≠ 0)
    (h : X * v = (d / e) • w + b • v + (a / d) • u) :
    e⁻¹ • w = (X - C b) * (d⁻¹ • v) -
      C ((d⁻¹)^2 / (a⁻¹)^2) * (a⁻¹ • u) := by
  have h₁ : d⁻¹ * (d / e) = e⁻¹ := by field_simp
  have h₂ : d⁻¹ * (a / d) = (d⁻¹)^2 / (a⁻¹)^2 * a⁻¹ := by field_simp
  rw [sub_mul, ← smul_eq_C_mul, ← smul_eq_C_mul, mul_smul_comm, h,
    smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul,
    h₁, h₂, mul_comm d⁻¹ b]
  abel

theorem monic_recursion : Specs.monicRecursion := by
  intro μ n hn hm hs
  have : IsFiniteMeasure μ := by
    apply (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1 : ℝ) ≠ 0)).mp
    simpa [FiniteMoment] using hm 0 (by omega)
  have ht := hm (2 * (n+1)) (by omega)
  have hG := (gram_support μ (n+1) ht).mpr hs
  obtain ⟨q, hq, _⟩ := orthonormal_polynomials_exist μ (n+1) (by omega) ht hG
  let L := fun i => (q i).leadingCoeff
  let p := fun i => (L i)⁻¹ • q i
  have hL (i : ℕ) (hi : i ≤ n+1) : L i ≠ 0 := (hq.1 i hi).2.1.ne'
  have hp (i : ℕ) (hi : i ≤ n+1) : IsMonicOrthogonal μ i (p i) := by
    have hnz := inv_ne_zero (hL i hi)
    refine ⟨?_, ?_, ?_⟩
    · change ((L i)⁻¹ • q i).leadingCoeff = 1
      rw [leadingCoeff_smul_of_smul_regular _ (IsSMulRegular.of_ne_zero hnz), smul_eq_mul]
      exact inv_mul_cancel₀ (hL i hi)
    · exact (natDegree_smul _ hnz).trans (hq.1 i hi).1
    · intro r hr
      simp only [p, eval_smul, smul_eq_mul, mul_assoc, integral_const_mul,
        (hq.1 i hi).2.2 r hr, mul_zero]
  have norm (i : ℕ) (hi : i ≤ n+1) :
      (∫ x : ℝ, ((p i).eval x)^2 ∂μ) = (L i)⁻¹ ^ 2 := by
    simp only [p, eval_smul, smul_eq_mul, mul_pow, integral_const_mul]
    simp only [pow_two, (hq.2 i hi i hi).2, ite_true, mul_one]
  have h0 := (hp 0 (by omega)).1.natDegree_eq_zero.mp (hp 0 (by omega)).2.1
  refine ⟨p, h0, ?_, ?_⟩
  · intro k hk
    have hkM := hm (2*k) (by omega)
    have hkG := gram_posDef_of_le μ hk hG
    have hkP := hp k hk
    refine ⟨hkP, fun r hr => monic_orthogonal_unique μ k hkM hkG hr hkP,
      polynomial_square_positive μ k hkM hkG _ hkP.1.ne_zero hkP.2.1.le, ?_⟩
    by_cases hz : k = 0
    · subst k
      refine ⟨Fin.elim0, fun i => Fin.elim0 i, by simp [h0], ?_,
        fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
      simp [h0, IsRoot]
    obtain ⟨r, _, hu, z, inj, fac, roots, mult, loc, _⟩ :=
      (gaussian_quadrature μ k (by omega) hkM).2 hkG
    rw [hu _ hkP]
    exact ⟨z, inj, fac, roots, mult, loc⟩
  · intro k hk hkn
    have h := ((three_term_recurrence μ (n+1) (by omega) ht hG q hq).2.2 k
      (by omega)).2.2
    simp only [recurrenceBeta, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel,
      show k ≠ 0 by omega] at h
    refine ⟨recurrenceAlpha μ q k, (L k)⁻¹ ^ 2 / (L (k-1))⁻¹ ^ 2, ?_, ?_, ?_⟩
    · exact div_pos (sq_pos_of_ne_zero (inv_ne_zero (hL k (by omega))))
        (sq_pos_of_ne_zero (inv_ne_zero (hL (k-1) (by omega))))
    · rw [norm k (by omega), norm (k-1) (by omega)]
    · exact rescale_step _ _ _ _ _ _ _ (hL (k-1) (by omega)) (hL k (by omega))
        (hL (k+1) (by omega)) h

end JointExpansions.AN14

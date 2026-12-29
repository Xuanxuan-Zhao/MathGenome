import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C05_PEARSON_EQUATIONS
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.JacobiPearson
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.LaguerrePearson
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.HermitePearson
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C03_CLASSICAL_INTERVAL

open Polynomial Polynomial.Chebyshev JointExpansions.AN13 Specs.JointExpansions.AN14
namespace JointExpansions.AN14

private theorem symmetricRow (n : ℕ) (P : ℝ[X]) (a k μ : ℝ)
    (ha : -1 < a) (hd : P.degree = n)
    (hP : ∃ c : ℝ, c ≠ 0 ∧ jacobi a a n = c • P)
    (hk : a + a + 2 = k) (hμ : jacobiEigenvalue a a n = μ) :
    pearsonRow n P
      (fun p => (1 - X^2) * derivative (derivative p) - C k * X * derivative p) μ := by
  obtain ⟨c, hc, he⟩ := hP
  have sol (p : ℝ[X]) :
      (1 - X^2) * derivative (derivative p) - C k * X * derivative p + C μ * p = 0 ↔
        ∃ d : ℝ, p = d • P := by
    have h := jacobiSolutions a a n ha ha p
    rw [jacobiOp, sub_self, map_zero, zero_sub, neg_mul, ← sub_eq_add_neg,
      hk, hμ, he] at h
    rw [h]
    simp only [← smul_eq_C_mul, smul_smul]
    constructor
    · rintro ⟨d, rfl⟩
      exact ⟨d * c, rfl⟩
    · rintro ⟨d, rfl⟩
      exact ⟨d / c, by rw [div_mul_cancel₀ _ hc]⟩
  exact ⟨hd, (sol P).mpr ⟨1, (one_smul ℝ P).symm⟩, sol⟩

theorem pearsonEquations : Specs.JointExpansions.AN14.pearsonEquations := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b ha hb n
    refine ⟨jacobiDegree a b n ha hb, jacobiPearson a b n ha hb, fun p => ?_⟩
    simpa only [smul_eq_C_mul] using jacobiSolutions a b n ha hb p
  · intro a ha n
    exact ⟨(laguerre_degree a n).1, laguerre_equation a ha n, laguerre_eigenspace a ha n⟩
  · intro n
    refine ⟨(hermitePhys_degree n).1, hermitePhys_equation n, fun p => ?_⟩
    simpa only [smul_eq_C_mul] using hermitePhys_solutions n p
  · intro n
    have h : (-1 : ℝ) < 0 := by norm_num
    exact ⟨rfl, symmetricRow n (legendre n) 0 2 _ h (jacobiDegree 0 0 n h h)
      ⟨1, one_ne_zero, (one_smul ℝ (legendre n)).symm⟩ (by norm_num)
      (by unfold jacobiEigenvalue; ring)⟩
  · intro n
    simpa only [map_one, one_mul] using
      symmetricRow n (T ℝ n) (-1/2) 1 ((n : ℝ)^2) (by norm_num)
        (by simp [degree_T]) (jacobiChebyshev n).1 (by norm_num)
        (by unfold jacobiEigenvalue; ring)
  · intro n
    exact symmetricRow n (U ℝ n) (1/2) 3 _ (by norm_num)
      (degree_U_natCast ℝ n) (jacobiChebyshevU n).1 (by norm_num)
      (by unfold jacobiEigenvalue; ring)

end JointExpansions.AN14

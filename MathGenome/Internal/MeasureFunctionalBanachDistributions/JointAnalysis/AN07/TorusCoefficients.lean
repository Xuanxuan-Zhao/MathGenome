import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.TorusCoefficients
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.TorusProduct
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.BilinearBound
import Mathlib.Analysis.Normed.Module.Seminorm.Norm

open ExpandedFA.PartIV.Periodic
namespace JointAnalysis.AN07.TorusCoefficients
open TorusProductSpec

lemma frequencyNorm_blocks (a b : ℕ) (n : Lattice (a+b)) :
    frequencyNorm (blocks a b ℤ n).1 ≤ frequencyNorm n ∧
    frequencyNorm (blocks a b ℤ n).2 ≤ frequencyNorm n := by
  have h : frequencyNorm n ^ 2 = frequencyNorm (blocks a b ℤ n).1 ^ 2 +
      frequencyNorm (blocks a b ℤ n).2 ^ 2 := by
    unfold frequencyNorm
    simp only [EuclideanSpace.real_norm_sq_eq]
    rw [Fin.sum_univ_add]
    rfl
  constructor
  · rw [← sq_le_sq₀ (frequencyNorm_nonneg _) (frequencyNorm_nonneg _), h]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · rw [← sq_le_sq₀ (frequencyNorm_nonneg _) (frequencyNorm_nonneg _), h]
    exact le_add_of_nonneg_left (sq_nonneg _)

private lemma character_bound {d D : ℕ} {k : Lattice d} {n : Lattice D}
    (h : frequencyNorm k ≤ frequencyNorm n) (r : ℕ) :
    smoothPartialSeminorm ℂ d r (character (-k)) ≤
      ((1 + 2 * Real.pi) * (1 + frequencyNorm n)) ^ r := by
  refine (character_partial_bound (-k) r).trans ?_
  rw [frequencyNorm_neg]
  have := frequencyNorm_nonneg k
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (add_le_add_right h _) (by positivity)) _

theorem coefficients : TorusCoefficientsSpec.coefficients := by
  intro a b _ _ B hB c
  obtain ⟨_, ma, wa⟩ := D04_04.smoothTopology a
  obtain ⟨_, mb, wb⟩ := D04_04.smoothTopology b
  obtain ⟨r, s, C, hC, bound⟩ := BilinearBound.increasingBound wa wb ma mb B hB
    (normSeminorm ℂ ℂ) continuous_norm
  have growth : PolynomialGrowth c := by
    refine ⟨C * (1 + 2 * Real.pi) ^ (r+s), by positivity, r+s, fun n => ?_⟩
    obtain ⟨hl, hr⟩ := frequencyNorm_blocks a b n
    refine (bound (character (-(blocks a b ℤ n).1))
      (character (-(blocks a b ℤ n).2))).trans ?_
    rw [mul_assoc C ((1 + 2 * Real.pi) ^ (r+s)), ← mul_pow, pow_add, ← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (character_bound hl r) hC.le)
      (character_bound hr s) (apply_nonneg _ _) (by
        have := frequencyNorm_nonneg n
        positivity)
  obtain ⟨U, hU, uniq, _⟩ := D04_04.torusDual (a+b) c growth
  exact ⟨growth, U, hU, uniq⟩

end JointAnalysis.AN07.TorusCoefficients

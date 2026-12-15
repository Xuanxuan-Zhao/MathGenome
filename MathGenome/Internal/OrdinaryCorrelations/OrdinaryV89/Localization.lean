import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.Localization
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.KernelTransform
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticTrivial
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Batteries.Tactic.OpenPrivate

open MeasureTheory
open ArithmeticFunction (vonMangoldt)
open OrdinaryV89.KernelTransformSpec (factor transform window)
open private coefficient_tsum from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticTrivial

namespace OrdinaryV89

noncomputable section

private theorem localization_log_ge {P : ℝ} (hP : Real.exp 4 ≤ P) :
    4 ≤ Real.log P := (Real.le_log_iff_exp_le ((Real.exp_pos 4).trans_le hP)).2 hP

private theorem localization_order_pos {P : ℝ} (hP : Real.exp 4 ≤ P) :
    1 ≤ ⌊Real.log P⌋₊ :=
  Nat.le_floor (by
    simpa only [Nat.cast_one] using
      (show (1 : ℝ) ≤ Real.log P by linarith [localization_log_ge hP]))

private def localizationMultiplier (Φ : ℝ → ℂ) (P t : ℝ) : ℂ :=
  transform Φ P t * Complex.exp (↑(-(t * Real.log P)) * Complex.I)

private theorem localization_term_split {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    (Φ : ℝ → ℂ) (P w t : ℝ) (m n : ℕ) :
    localizationMultiplier Φ P t * sexticVonMangoldtTerm ψ (w + t) m n =
      sexticVonMangoldtTerm ψ w m n *
        (transform Φ P t * Complex.exp (↑(t * (Real.log (n : ℝ) - Real.log P)) * Complex.I)) := by
  unfold localizationMultiplier sexticVonMangoldtTerm LocalUniformity.archimedeanTwist
  have hPhase :
      Complex.exp (↑(-(t * Real.log P)) * Complex.I) *
          Complex.exp (↑(w + t) * Complex.I * ↑(Real.log (n : ℝ))) =
        Complex.exp (↑w * Complex.I * ↑(Real.log (n : ℝ))) *
          Complex.exp (↑(t * (Real.log (n : ℝ) - Real.log P)) * Complex.I) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [div_eq_mul_inv]
  calc
    _ = (Complex.exp (↑(-(t * Real.log P)) * Complex.I) *
          Complex.exp (↑(w + t) * Complex.I * ↑(Real.log (n : ℝ)))) *
          (transform Φ P t * characterSequence ψ n * (vonMangoldt n : ℂ) *
            (Real.log (n : ℝ) : ℂ) ^ (m - 1) * ((m.factorial : ℂ) * (n : ℂ) ^ 2)⁻¹) := by ring
    _ = _ := by rw [hPhase]; ring

private theorem localization_tsum {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    (Φ : ℝ → ℂ) (P w t : ℝ) (m : ℕ) (hm : 1 ≤ m) :
    localizationMultiplier Φ P t * sexticCoefficient ψ (w + t) m =
      ∑' n, localizationMultiplier Φ P t * sexticVonMangoldtTerm ψ (w + t) m n := by
  rw [coefficient_tsum ψ (w + t) m hm, tsum_mul_left]

theorem localization_absolute : LocalizationSpec.absoluteStatement := by
  intro Φ hΦ q _ ψ _ P w hP
  let m := ⌊Real.log P⌋₊
  have hm : 1 ≤ m := localization_order_pos hP
  let F (n : ℕ) (t : ℝ) :=
    localizationMultiplier Φ P t * sexticVonMangoldtTerm ψ (w + t) m n
  let c (n : ℕ) := ‖sexticVonMangoldtTerm ψ w m n‖
  have hTransform := (KernelTransform.inversion Φ hΦ P hP).1
  have hNorm (n : ℕ) (t : ℝ) : ‖F n t‖ = c n * ‖transform Φ P t‖ := by
    simp only [F, c, localization_term_split, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hMeas (n : ℕ) : Measurable (F n) := by
    have hCont := ((KernelTransform.transformBounds Φ hΦ).1 P hP).continuous
    have hExp : Continuous (fun t : ℝ =>
        Complex.exp (↑(t * (Real.log (n : ℝ) - Real.log P)) * Complex.I)) := by fun_prop
    simp only [F, localization_term_split]
    exact (continuous_const.mul (hCont.mul hExp)).measurable
  have hSummable : Summable c := (sexticCoefficient_vonMangoldt ψ w m hm).1
  change Integrable (fun t => localizationMultiplier Φ P t * sexticCoefficient ψ (w + t) m) ∧
    (∀ n, Integrable (F n)) ∧ Summable (fun n => ∫ t : ℝ, ‖F n t‖)
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨C, _, hC⟩ := sexticCoefficient_principal_bound
    refine (hTransform.norm.mul_const (C / (m : ℝ))).mono' ?_ ?_
    · simp_rw [localization_tsum ψ Φ P w _ m hm]
      exact (Measurable.tsum hMeas).aestronglyMeasurable
    · filter_upwards with t
      simp only [localizationMultiplier, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact mul_le_mul_of_nonneg_left
        ((norm_sexticCoefficient_le_principal ψ (w + t) m hm).trans (hC m hm)) (norm_nonneg _)
  · intro n
    exact (hTransform.norm.const_mul (c n)).mono' (hMeas n).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => (hNorm n t).le)
  · simp_rw [hNorm, integral_const_mul]
    exact hSummable.mul_right _

private theorem localization_weight_cancel {P x : ℝ} (hP : 0 < P) (hy : 0 < Real.log P)
    (hx : 1 < x) {m : ℕ} (hm : 1 ≤ m) :
    P ^ 2 * (m.factorial : ℝ) * Real.log P ^ (1 - (m : ℝ)) *
        Real.exp (2 * Real.log (x / P)) * (1 + Real.log (x / P) / Real.log P) ^ (1 - (m : ℝ)) *
        Real.log x ^ (m - 1) =
      (m.factorial : ℝ) * x ^ 2 := by
  have hx₀ : 0 < x := by linarith
  have hz : 0 < Real.log x := Real.log_pos hx
  have hRatio : 1 + Real.log (x / P) / Real.log P = Real.log x / Real.log P := by
    rw [Real.log_div hx₀.ne' hP.ne']
    field_simp
    ring
  have hExp : Real.exp (2 * Real.log (x / P)) = (x / P) ^ 2 := by
    rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.exp_nat_mul, Real.exp_log (div_pos hx₀ hP)]
  have hPower : Real.log P ^ (1 - (m : ℝ)) * (Real.log x / Real.log P) ^ (1 - (m : ℝ)) *
      Real.log x ^ (m - 1) = 1 := by
    rw [← Real.mul_rpow hy.le (div_nonneg hz.le hy.le)]
    rw [show Real.log P * (Real.log x / Real.log P) = Real.log x by field_simp]
    rw [show (1 - (m : ℝ)) = -((m - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hm, Nat.cast_one]; ring,
      Real.rpow_neg hz.le, Real.rpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hz.ne')]
  rw [hRatio, hExp]
  calc
    _ = (P ^ 2 * (x / P) ^ 2) * (m.factorial : ℝ) *
          (Real.log P ^ (1 - (m : ℝ)) * (Real.log x / Real.log P) ^ (1 - (m : ℝ)) *
            Real.log x ^ (m - 1)) := by ring
    _ = _ := by rw [hPower, mul_one]; field_simp

private theorem localization_term_cancel {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    (Φ : ℝ → ℂ) {P : ℝ} (hP : Real.exp 4 ≤ P) (w : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    (factor P : ℂ) * (sexticVonMangoldtTerm ψ w ⌊Real.log P⌋₊ n *
      window Φ P (Real.log ((n : ℝ) / P))) =
        Φ ((n : ℝ) / P) * (vonMangoldt n : ℂ) * characterSequence ψ n *
          LocalUniformity.archimedeanTwist w n := by
  have hP₀ := (Real.exp_pos 4).trans_le hP
  have hy : 0 < Real.log P := by linarith [localization_log_ge hP]
  have hn₁ : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn₀ : 0 < (n : ℝ) := by linarith
  have hExp := Real.exp_log (div_pos hn₀ hP₀)
  have hWeight := localization_weight_cancel hP₀ hy hn₁ (localization_order_pos hP)
  have hWeightC := congrArg Complex.ofReal hWeight
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast] at hWeightC
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hmC : (⌊Real.log P⌋₊.factorial : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_ne_zero ⌊Real.log P⌋₊)
  unfold factor sexticVonMangoldtTerm window
  rw [hExp]
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast]
  calc
    _ = ((P ^ 2 * (⌊Real.log P⌋₊.factorial : ℂ) *
          (↑(Real.log P ^ (1 - (⌊Real.log P⌋₊ : ℝ))) : ℂ) *
          (Real.exp (2 * Real.log ((n : ℝ) / P)) : ℂ) *
          (↑((1 + Real.log ((n : ℝ) / P) / Real.log P) ^ (1 - (⌊Real.log P⌋₊ : ℝ))) : ℂ) *
          (Real.log (n : ℝ) : ℂ) ^ (⌊Real.log P⌋₊ - 1)) *
        (Φ ((n : ℝ) / P) * (vonMangoldt n : ℂ) * characterSequence ψ n *
          LocalUniformity.archimedeanTwist w n)) /
        ((⌊Real.log P⌋₊.factorial : ℂ) * (n : ℂ) ^ 2) := by ring
    _ = _ := by
      rw [hWeightC]
      exact (div_eq_iff (mul_ne_zero hmC (pow_ne_zero _ hnC))).2 (mul_comm _ _)

theorem localization_identity : LocalizationSpec.identityStatement := by
  intro Φ hΦ q inst ψ hψ P w hP
  let m := ⌊Real.log P⌋₊
  have hm : 1 ≤ m := localization_order_pos hP
  let F (n : ℕ) (t : ℝ) :=
    localizationMultiplier Φ P t * sexticVonMangoldtTerm ψ (w + t) m n
  obtain ⟨_, hInt, hSum⟩ := localization_absolute Φ hΦ ψ hψ P w hP
  change (∑' n : ℕ, _) = ((factor P / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ,
    localizationMultiplier Φ P t * sexticCoefficient ψ (w + t) m
  simp_rw [localization_tsum ψ Φ P w _ m hm]
  rw [← integral_tsum_of_summable_integral_norm (F := F) hInt hSum, ← tsum_mul_left]
  apply tsum_congr
  intro n
  change _ = ((factor P / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ, F n t
  by_cases hn : 2 ≤ n
  · have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hp₀ : 0 < P := (Real.exp_pos 4).trans_le hP
    have hLog := Real.log_div hn₀.ne' hp₀.ne'
    simp_rw [F, localization_term_split, ← hLog]
    rw [integral_const_mul, Complex.ofReal_div, div_eq_mul_inv (factor P : ℂ)]
    rw [show (↑(factor P) * (↑(2 * Real.pi) : ℂ)⁻¹) *
        (sexticVonMangoldtTerm ψ w m n *
          ∫ t : ℝ, transform Φ P t * Complex.exp (↑(t * Real.log ((n : ℝ) / P)) * Complex.I)) =
        (factor P : ℂ) * (sexticVonMangoldtTerm ψ w m n *
          ((↑(2 * Real.pi) : ℂ)⁻¹ *
            ∫ t : ℝ, transform Φ P t * Complex.exp (↑(t * Real.log ((n : ℝ) / P)) * Complex.I)))
        by ring]
    rw [← (KernelTransform.inversion Φ hΦ P hP).2]
    exact (localization_term_cancel ψ Φ hP w hn).symm
  · have h : n = 0 ∨ n = 1 := by omega
    rcases h with rfl | rfl <;> simp [F, sexticVonMangoldtTerm]

end
end OrdinaryV89

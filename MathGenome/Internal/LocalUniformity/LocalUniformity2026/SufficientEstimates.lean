import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SufficientEstimates
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Ordinary
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.NumberTheory.DirichletCharacter.Bounds

open scoped ContDiff
open MeasureTheory

namespace LocalUniformity.SufficientEstimates

open SufficientEstimatesSpec

theorem primeMajorantExists : primeMajorantExistsStatement := by
  let Φ : ContDiffBump (3 / 2 : ℝ) :=
    { rIn := 1 / 2
      rOut := 3 / 4
      rIn_pos := by norm_num
      rIn_lt_rOut := by norm_num }
  refine ⟨Φ, Φ.contDiff, Φ.hasCompactSupport, ?_, fun _ => Φ.nonneg, ?_⟩
  · rw [Φ.tsupport_eq]
    intro x hx
    have hd : |x - 3 / 2| ≤ (3 / 4 : ℝ) := by
      simpa [Real.dist_eq, Φ] using hx
    exact ⟨by linarith [(abs_le.mp hd).1], by linarith [(abs_le.mp hd).2]⟩
  · intro x hx
    rw [Φ.one_of_mem_closedBall]
    rw [Metric.mem_closedBall, Real.dist_eq]
    exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩

private theorem majorant_zero {Φ : ℝ → ℝ} (hΦ : IsPrimeMajorant Φ)
    {x : ℝ} (hx : x ∉ Set.Ioo (1 / 2 : ℝ) 3) : Φ x = 0 := by
  by_contra h
  exact hx (hΦ.2.2.1 (subset_tsupport _ h))

private theorem majorantBound {Φ : ℝ → ℝ} (hΦ : IsPrimeMajorant Φ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, Φ x ≤ M := by
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (show (1 / 2 : ℝ) ≤ 3 by norm_num)) hΦ.1.continuous.continuousOn
  refine ⟨Φ m, hΦ.2.2.2.1 m, fun x => ?_⟩
  by_cases hx : x ∈ Set.Icc (1 / 2 : ℝ) 3
  · exact hmax hx
  · rw [majorant_zero hΦ (fun h => hx ⟨h.1.le, h.2.le⟩)]
    exact hΦ.2.2.2.1 m

private theorem norm_archimedeanTwist (w : ℝ) (n : ℕ) :
    ‖archimedeanTwist w n‖ = 1 := by
  simp only [archimedeanTwist, Complex.norm_exp, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, zero_mul, sub_zero, Real.exp_zero]

private theorem kernel_le {Φ : ℝ → ℝ} (hΦ : IsPrimeMajorant Φ)
    {M : ℝ} (hM : ∀ x, Φ x ≤ M) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (P w : ℝ) :
    ‖primeKernel Φ χ P w‖ ≤ M * Chebyshev.theta (3 * P) := by
  have hsum : Chebyshev.theta (3 * P) =
      ∑ p ∈ primesUpTo (3 * P), Real.log (p : ℝ) := by
    rw [Chebyshev.theta_eq_sum_primesLE]
    congr 1
    ext p
    simp only [Nat.mem_primesLE, primesUpTo, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun ⟨hle, hp⟩ => ⟨⟨hp.one_le, hle⟩, hp⟩, fun ⟨⟨_, hle⟩, hp⟩ => ⟨hle, hp⟩⟩
  rw [primeKernel, hsum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
  have hp' := ((LocalUniformity.mem_primesUpTo (3 * P) p).mp hp).1
  have hl : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp'.one_le)
  have hχ : ‖characterSequence χ p‖ ≤ 1 := χ.norm_le_one _
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl,
    abs_of_nonneg (hΦ.2.2.2.1 _), norm_archimedeanTwist, mul_one]
  calc
    _ ≤ Φ ((p : ℝ) / P) * Real.log (p : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hχ (mul_nonneg (hΦ.2.2.2.1 _) hl)
    _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_right (hM _) hl

private theorem mellin_le {Φ : ℝ → ℝ} (hΦ : IsPrimeMajorant Φ)
    {M : ℝ} (hM : ∀ x, Φ x ≤ M) (w : ℝ) :
    ‖mellin (fun x => (Φ x : ℂ)) (1 + (w : ℂ) * Complex.I)‖ ≤ M * (5 / 2) := by
  let f : ℝ → ℂ := fun x => (x : ℂ) ^ ((1 + (w : ℂ) * Complex.I) - 1) • (Φ x : ℂ)
  have hcut : (∫ x in Set.Ioi (0 : ℝ), f x) = ∫ x in Set.Icc (1 / 2 : ℝ) 3, f x := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    · intro x hx
      exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hx.1
    · intro x hx
      have hz := majorant_zero hΦ (fun h => hx.2 ⟨h.1.le, h.2.le⟩)
      simp [f, hz]
  change ‖∫ x in Set.Ioi (0 : ℝ), f x‖ ≤ _
  rw [hcut]
  have h := norm_setIntegral_le_of_norm_le_const (f := f) (C := M)
    (s := Set.Icc (1 / 2 : ℝ) 3) (isCompact_Icc.measure_lt_top (μ := volume)) ?_
  · simpa only [Real.volume_real_Icc_of_le (show (1 / 2 : ℝ) ≤ 3 by norm_num),
      show (3 : ℝ) - 1 / 2 = 5 / 2 by norm_num] using h
  · intro x (hx : x ∈ Set.Icc (1 / 2 : ℝ) 3)
    have hx' : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
    simp only [f, norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hx',
      Complex.sub_re, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
      add_zero, sub_self, Real.rpow_zero, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hΦ.2.2.2.1 x)]
    exact hM x

private theorem pole_le {Φ : ℝ → ℝ} (hΦ : IsPrimeMajorant Φ)
    {M : ℝ} (hM : ∀ x, Φ x ≤ M) (hM₀ : 0 ≤ M) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {P : ℝ} (hP : 0 < P) (w : ℝ) :
    ‖poleTerm Φ χ P w‖ ≤ P * (M * (5 / 2)) := by
  classical
  unfold poleTerm
  split_ifs
  · rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hP]
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero,
      add_zero, Real.rpow_one]
    exact mul_le_mul_of_nonneg_left (mellin_le hΦ hM w) hP.le
  · simp only [norm_zero]
    positivity

private theorem extendKernel {ρ : ℝ} {Φ : ℝ → ℝ} (hΦ : IsPrimeMajorant Φ)
    (h : RestrictedKernelEstimate ρ Φ) : FullKernelEstimate ρ Φ := by
  obtain ⟨M, hM₀, hM⟩ := majorantBound hΦ
  obtain ⟨A, hA, hψ⟩ := Ordinary.psiBound
  obtain ⟨C, hC, hrestricted⟩ := h
  let D : ℝ := 3 * M * A + M * (5 / 2)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨max C D, hC.trans (le_max_left _ _), fun q _ χ P w hP _ => ?_⟩
  have hP' : 0 < P := by linarith
  have he₂ : 0 ≤ Real.sqrt P * Real.log (2 * P) ^ 2 := by positivity
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hlog : 0 ≤ logConductorHeight q w := by
    unfold logConductorHeight
    apply Real.log_nonneg
    calc
      1 ≤ (2 : ℝ) * 1 * 3 := by norm_num
      _ ≤ 2 * (q : ℝ) * (3 + |w|) := by
        gcongr
        exact le_add_of_nonneg_right (abs_nonneg w)
  have he : 0 ≤ kernelError ρ P q w :=
    add_nonneg (mul_nonneg (Real.rpow_nonneg hP'.le _) hlog) he₂
  by_cases hr : logConductorHeight q w ≤ P ^ ρ
  · exact (hrestricted q χ P w hP hr).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) he)
  · have hPE : P ≤ kernelError ρ P q w := by
      calc
        P = P ^ (1 - ρ) * P ^ ρ := by
          rw [← Real.rpow_add hP', sub_add_cancel, Real.rpow_one]
        _ ≤ P ^ (1 - ρ) * logConductorHeight q w :=
          mul_le_mul_of_nonneg_left (le_of_not_ge hr) (Real.rpow_nonneg hP'.le _)
        _ ≤ kernelError ρ P q w := le_add_of_nonneg_right he₂
    have hθ := (Chebyshev.theta_le_psi (3 * P)).trans (hψ (3 * P) (by linarith))
    calc
      _ ≤ ‖primeKernel Φ χ P w‖ + ‖poleTerm Φ χ P w‖ := norm_sub_le _ _
      _ ≤ M * (A * (3 * P)) + P * (M * (5 / 2)) :=
        add_le_add ((kernel_le hΦ hM χ P w).trans (mul_le_mul_of_nonneg_left hθ hM₀))
          (pole_le hΦ hM hM₀ χ hP' w)
      _ = D * P := by dsimp [D]; ring
      _ ≤ D * kernelError ρ P q w := mul_le_mul_of_nonneg_left hPE hD
      _ ≤ max C D * kernelError ρ P q w := mul_le_mul_of_nonneg_right (le_max_right _ _) he

theorem sufficientEstimates : sufficientEstimatesStatement := by
  intro ρ hρ hρmax Φ hΦ hψ hK
  exact ⟨extendKernel hΦ hK, Ordinary.psiBound, Ordinary.piBound,
    Ordinary.weightedMertens, Ordinary.reciprocalMertens, Ordinary.primeProduct,
    Ordinary.dyadicPrimes ρ hρ hρmax hψ, Ordinary.primeTail, Ordinary.weightedMangoldt⟩

end LocalUniformity.SufficientEstimates

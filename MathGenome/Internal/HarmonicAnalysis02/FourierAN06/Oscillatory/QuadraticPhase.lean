import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Oscillatory.QuadraticPhase
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Complex Filter GaussianFourier MeasureTheory Set
open scoped Asymptotics BigOperators ContDiff FourierTransform InnerProductSpace SchwartzMap Topology

namespace FourierAN06.Oscillatory

noncomputable section

private abbrev PhaseSpace (d : ℕ) := EuclideanSpace ℝ (Fin d)

private def gaussian {d : ℕ} (A : Fin d → ℂ) (y : PhaseSpace d) : ℂ :=
  exp (-∑ j, A j * (y j : ℂ) ^ 2)

private def frequencyGaussian {d : ℕ} (A : Fin d → ℂ) (ξ : PhaseSpace d) : ℂ :=
  exp (∑ j, -(↑((Real.pi * ξ j) ^ 2) : ℂ) / A j)

private def gaussianFactor {d : ℕ} (A : Fin d → ℂ) : ℂ :=
  ∏ j, (↑Real.pi / A j) ^ (1 / 2 : ℂ)

private theorem continuous_gaussian {d : ℕ} (A : Fin d → ℂ) :
    Continuous (gaussian A) := by
  unfold gaussian
  fun_prop

private theorem continuous_frequencyGaussian {d : ℕ} {A : Fin d → ℂ}
    (_hA : ∀ j, A j ≠ 0) : Continuous (frequencyGaussian A) := by
  unfold frequencyGaussian
  fun_prop

private theorem inverse_fourier {d : ℕ} (B : 𝓢(PhaseSpace d, ℂ)) (y : PhaseSpace d) :
    B y = ∫ ξ, exp (↑(2 * Real.pi * ⟪ξ, y⟫_ℝ) * I) * (𝓕 B) ξ := by
  have h : (𝓕⁻ (𝓕 B : 𝓢(PhaseSpace d, ℂ)) : 𝓢(PhaseSpace d, ℂ)) = B := by simp
  calc
    B y = (𝓕⁻ ((𝓕 B : 𝓢(PhaseSpace d, ℂ)) : PhaseSpace d → ℂ)) y := by
      rw [← SchwartzMap.fourierInv_coe, h]
    _ = _ := by rw [Real.fourierInv_eq']; rfl

private theorem norm_gaussian {d : ℕ} {A : Fin d → ℂ} {h : ℝ}
    (hA : ∀ j, (A j).re = h) (y : PhaseSpace d) :
    ‖gaussian A y‖ = Real.exp (-h * ‖y‖ ^ 2) := by
  rw [gaussian, Complex.norm_exp, EuclideanSpace.real_norm_sq_eq]
  congr 1
  simp only [neg_re, re_sum, ← ofReal_pow, mul_comm (A _), re_ofReal_mul, hA]
  rw [neg_mul, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

private theorem norm_frequencyGaussian_le {d : ℕ} {A : Fin d → ℂ}
    (hA : ∀ j, 0 ≤ (A j).re) (ξ : PhaseSpace d) :
    ‖frequencyGaussian A ξ‖ ≤ 1 := by
  rw [frequencyGaussian, Complex.norm_exp, ← Real.exp_zero, Real.exp_le_exp, re_sum]
  apply Finset.sum_nonpos
  intro j _
  rw [← ofReal_neg, Complex.div_re]
  simp only [ofReal_re, ofReal_im, zero_mul, zero_div, add_zero, neg_mul, neg_div, neg_nonpos]
  positivity [hA j, Complex.normSq_nonneg (A j)]

private theorem integral_gaussian_kernel {d : ℕ} {A : Fin d → ℂ}
    (hA : ∀ j, 0 < (A j).re) (ξ : PhaseSpace d) :
    (∫ y : PhaseSpace d, gaussian A y * exp (↑(2 * Real.pi * ⟪ξ, y⟫_ℝ) * I)) =
      gaussianFactor A * frequencyGaussian A ξ := by
  have hA0 (j) : A j ≠ 0 := by
    intro hj
    simpa [hj] using hA j
  rw [← (PiLp.volume_preserving_toLp (Fin d)).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  let c (j : Fin d) : ℂ := ↑(2 * Real.pi * ξ j) * I
  have hk (y : Fin d → ℝ) :
      gaussian A (WithLp.toLp 2 y) *
          exp (↑(2 * Real.pi * ⟪ξ, WithLp.toLp 2 y⟫_ℝ) * I) =
        exp (-∑ j, A j * (y j : ℂ) ^ 2 + ∑ j, c j * y j) := by
    rw [gaussian, ← Complex.exp_add]
    congr 1
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, c,
      Finset.mul_sum, ofReal_sum, Finset.sum_mul, ofReal_mul]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  change (∫ y : Fin d → ℝ, gaussian A (WithLp.toLp 2 y) *
    exp (↑(2 * Real.pi * ⟪ξ, WithLp.toLp 2 y⟫_ℝ) * I)) = _
  simp_rw [hk, integral_cexp_neg_sum_mul_add hA c,
    Finset.prod_mul_distrib, ← Complex.exp_sum, gaussianFactor, frequencyGaussian]
  congr 2
  exact Finset.sum_congr rfl fun j _ => by
    dsimp [c]
    have hI : I ^ 2 = -1 := I_sq
    push_cast
    rw [mul_pow, hI]
    field_simp
    ring

private theorem damped_identity {d : ℕ} (B : 𝓢(PhaseSpace d, ℂ))
    {A : Fin d → ℂ} {h : ℝ} (hh : 0 < h) (hA : ∀ j, (A j).re = h) :
    (∫ y, gaussian A y * B y) =
      gaussianFactor A * ∫ ξ, (𝓕 B) ξ * frequencyGaussian A ξ := by
  let F (y ξ : PhaseSpace d) :=
    gaussian A y * exp (↑(2 * Real.pi * ⟪ξ, y⟫_ℝ) * I) * (𝓕 B) ξ
  have hg : Integrable (fun y : PhaseSpace d => Real.exp (-h * ‖y‖ ^ 2)) := by
    have H := integrable_cexp_neg_mul_sq_norm_add
      (V := PhaseSpace d) (b := (h : ℂ)) (by simpa using hh) 0 0
    simpa only [zero_mul, add_zero, ← ofReal_pow, ← ofReal_neg, ← ofReal_mul,
      ← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      using H.norm
  have hF : Integrable (Function.uncurry F) ((volume : Measure (PhaseSpace d)).prod volume) := by
    refine (hg.mul_prod (𝓕 B).integrable.norm).mono' ?_ ?_
    · change AEStronglyMeasurable (fun p : PhaseSpace d × PhaseSpace d => F p.1 p.2) _
      have := continuous_gaussian A
      dsimp [F]
      fun_prop
    · exact ae_of_all _ fun p => by
        simp only [Function.uncurry, F, norm_mul, norm_gaussian hA, norm_exp_ofReal_mul_I,
          mul_one, le_refl]
  calc
    _ = ∫ y, ∫ ξ, F y ξ := by
      apply integral_congr_ae
      exact ae_of_all _ fun y => by
        change gaussian A y * B y = ∫ ξ, F y ξ
        rw [inverse_fourier B y, ← integral_const_mul]
        simp only [F, mul_assoc]
    _ = ∫ ξ, ∫ y, F y ξ := integral_integral_swap hF
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun ξ => by
        simp only [F, integral_mul_const, integral_gaussian_kernel (fun j => (hA j).symm ▸ hh)]
        ring

private theorem undamped_identity {d : ℕ} (B : 𝓢(PhaseSpace d, ℂ))
    {a : Fin d → ℂ} (ha : ∀ j, (a j).re = 0) (ha0 : ∀ j, a j ≠ 0)
    (hslit : ∀ j, (↑Real.pi : ℂ) / a j ∈ slitPlane) :
    (∫ y, gaussian a y * B y) =
      gaussianFactor a * ∫ ξ, (𝓕 B) ξ * frequencyGaussian a ξ := by
  let A (t : ℝ) (j : Fin d) : ℂ := (t : ℂ) + a j
  have hzero : A 0 = a := by ext j; simp [A]
  have hRe (t : ℝ) (j : Fin d) : (A t j).re = t := by simp [A, ha]
  let l := 𝓝[Set.Ioi (0 : ℝ)] 0
  have : l.NeBot := by dsimp [l]; infer_instance
  have hpos : ∀ᶠ t in l, 0 < t := self_mem_nhdsWithin
  have hlim (j : Fin d) : Tendsto (fun t => A t j) l (𝓝 (a j)) := by
    have hc : ContinuousAt (fun t => A t j) 0 := by unfold A; fun_prop
    simpa only [hzero] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hleft : Tendsto (fun t => ∫ y, gaussian (A t) y * B y) l
      (𝓝 (∫ y, gaussian a y * B y)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun y => ‖B y‖)
    · exact Eventually.of_forall fun t => by
        have := continuous_gaussian (A t)
        fun_prop
    · filter_upwards [hpos] with t ht
      exact ae_of_all _ fun y => by
        rw [norm_mul, norm_gaussian (hRe t)]
        apply mul_le_of_le_one_left (norm_nonneg _)
        rw [← Real.exp_zero, Real.exp_le_exp, neg_mul, neg_nonpos]
        positivity
    · exact B.integrable.norm
    · exact ae_of_all _ fun y => by
        unfold gaussian
        exact ((tendsto_finsetSum Finset.univ (fun j _ => (hlim j).mul_const _)).neg.cexp).mul_const _
  have hright : Tendsto (fun t => ∫ ξ, (𝓕 B) ξ * frequencyGaussian (A t) ξ) l
      (𝓝 (∫ ξ, (𝓕 B) ξ * frequencyGaussian a ξ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun ξ => ‖(𝓕 B) ξ‖)
    · filter_upwards [hpos] with t ht
      have hnt (j) : A t j ≠ 0 := by
        intro hz
        have hr : (A t j).re = t := hRe t j
        rw [hz, zero_re] at hr
        exact ht.ne' hr.symm
      have := continuous_frequencyGaussian hnt
      fun_prop
    · filter_upwards [hpos] with t ht
      exact ae_of_all _ fun ξ => by
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _)
          (norm_frequencyGaussian_le (fun j => (hRe t j).symm ▸ ht.le) ξ)
    · exact (𝓕 B).integrable.norm
    · exact ae_of_all _ fun ξ => by
        unfold frequencyGaussian
        exact (tendsto_finsetSum Finset.univ (fun j _ =>
          tendsto_const_nhds.div (hlim j) (ha0 j))).cexp.const_mul _
  have hfactor : Tendsto (fun t => gaussianFactor (A t)) l (𝓝 (gaussianFactor a)) := by
    unfold gaussianFactor
    exact tendsto_finsetProd Finset.univ fun j _ =>
      (continuousAt_cpow_const (hslit j)).tendsto.comp
        (tendsto_const_nhds.div (hlim j) (ha0 j))
  apply tendsto_nhds_unique hleft
  refine (hfactor.mul hright).congr' ?_
  filter_upwards [hpos] with t ht
  exact (damped_identity B ht (hRe t)).symm

private def boundaryCoefficient (s L : ℝ) : ℂ :=
  -(↑(L * s / 2) : ℂ) * I

private theorem boundaryCoefficient_ne_zero {s L : ℝ} (hL : 0 < L)
    (hs : s = -1 ∨ s = 1) : boundaryCoefficient s L ≠ 0 := by
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  exact mul_ne_zero (neg_ne_zero.mpr (ofReal_ne_zero.mpr (by positivity))) I_ne_zero

private theorem boundaryCoefficient_inv {s L : ℝ} (hL : 0 < L)
    (hs : s = -1 ∨ s = 1) : (boundaryCoefficient s L)⁻¹ = (↑(2 * s / L) : ℂ) * I := by
  have hL0 : (L : ℂ) ≠ 0 := ofReal_ne_zero.mpr hL.ne'
  have hs2 : (s : ℂ) ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  apply inv_eq_of_mul_eq_one_right
  unfold boundaryCoefficient
  push_cast
  field_simp
  ring_nf
  simp [hs2, I_sq]

private theorem boundary_sqrt {s r : ℝ} (hr : 0 < r) (hs : s = -1 ∨ s = 1) :
    ((r : ℂ) * ((s : ℂ) * I)) ^ (1 / 2 : ℂ) =
      (Real.sqrt r : ℂ) * exp (↑(Real.pi * s / 4) * I) := by
  have hnorm : ‖(s : ℂ) * I‖ = 1 := by
    rcases hs with rfl | rfl <;> simp
  have harg : arg ((s : ℂ) * I) = Real.pi * s / 2 := by
    rcases hs with rfl | rfl <;> simp [arg_neg_I, neg_div]
  have hp : (1 / 2 : ℂ) = ↑(1 / 2 : ℝ) := by norm_num
  rw [hp, cpow_ofReal, ← Complex.exp_ofReal_mul_I, arg_real_mul _ hr, harg, norm_mul, hnorm, mul_one,
    Complex.norm_real, Real.norm_of_nonneg hr.le, Real.sqrt_eq_rpow]
  congr 2
  push_cast
  ring

/-- The exact Fourier representation for a diagonal quadratic phase. -/
theorem quadratic_phase_fourier : Specs.FourierAN06.Oscillatory.quadraticPhaseFourierType := by
  intro d ε hε b hb hsupp L hL
  let B := hsupp.toSchwartzMap hb
  let a (j : Fin d) := boundaryCoefficient (ε j) L
  have ha (j) : (a j).re = 0 := by simp [a, boundaryCoefficient, mul_re]
  have ha0 (j) : a j ≠ 0 := boundaryCoefficient_ne_zero hL (hε j)
  have hai (j) : (a j)⁻¹ = (↑(2 * ε j / L) : ℂ) * I := boundaryCoefficient_inv hL (hε j)
  have hap (j) : (↑Real.pi : ℂ) / a j = (↑(2 * Real.pi / L) : ℂ) * ((ε j : ℂ) * I) := by
    rw [div_eq_mul_inv, hai j]
    push_cast
    ring
  have hslit (j) : (↑Real.pi : ℂ) / a j ∈ slitPlane := by
    rw [hap, mem_slitPlane_iff]
    right
    simp only [mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero, zero_mul, add_zero]
    have he : ε j ≠ 0 := by rcases hε j with h | h <;> rw [h] <;> norm_num
    exact mul_ne_zero (by positivity) he
  have hgauss (y : PhaseSpace d) :
      gaussian a y = exp ((↑(L * signedSquares ε y / 2) : ℂ) * I) := by
    unfold gaussian signedSquares
    congr 1
    simp only [a, boundaryCoefficient, ofReal_mul, ofReal_sum,
      ofReal_pow, Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hfreq (ξ : PhaseSpace d) :
      frequencyGaussian a ξ = exp ((↑((-2 * Real.pi ^ 2 * signedSquares ε ξ / L : ℝ)) : ℂ) * I) := by
    unfold frequencyGaussian signedSquares
    congr 1
    simp only [div_eq_mul_inv, hai, ofReal_mul, ofReal_inv, ofReal_neg, ofReal_pow,
      ofReal_ofNat, ofReal_sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hr : 0 < 2 * Real.pi / L := by positivity
  have hfactor : gaussianFactor a = quadraticLeadingFactor ε L := by
    unfold gaussianFactor quadraticLeadingFactor
    simp_rw [hap, boundary_sqrt hr (hε _)]
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← Complex.exp_sum]
    congr 1
    · simp only [Finset.card_univ, Fintype.card_fin, ← ofReal_pow]
      rw [Real.rpow_div_two_eq_sqrt _ hr.le, Real.rpow_natCast]
    · congr 1
      simp only [ofReal_mul, ofReal_sum, Finset.mul_sum, div_eq_mul_inv,
        Finset.sum_mul]
  change quadraticIntegral ε b L = _
  unfold quadraticIntegral
  have hB : (B : PhaseSpace d → ℂ) = b := rfl
  simpa only [hgauss, hfactor, hfreq, SchwartzMap.fourier_coe, hB] using
    undamped_identity B ha ha0 hslit

private theorem abs_signedSquares_le {d : ℕ} {ε : Fin d → ℝ}
    (hε : ∀ j, ε j = -1 ∨ ε j = 1) (ξ : PhaseSpace d) :
    |signedSquares ε ξ| ≤ ‖ξ‖ ^ 2 := by
  rw [signedSquares, EuclideanSpace.real_norm_sq_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ => ?_)
  have hj : |ε j| = 1 := by rcases hε j with h | h <;> simp [h]
  rw [abs_mul, hj, one_mul, abs_of_nonneg (sq_nonneg _)]

private theorem fourierIntegral_error {d : ℕ} {ε : Fin d → ℝ}
    (hε : ∀ j, ε j = -1 ∨ ε j = 1) (g : 𝓢(PhaseSpace d, ℂ)) (k : ℝ) :
    ‖(∫ ξ, g ξ * exp ((↑(k * signedSquares ε ξ) : ℂ) * I)) - (∫ ξ, g ξ)‖ ≤
      |k| * ∫ ξ, ‖ξ‖ ^ 2 * ‖g ξ‖ := by
  let F (ξ : PhaseSpace d) := g ξ * exp ((↑(k * signedSquares ε ξ) : ℂ) * I)
  have hF : Integrable F := by
    refine g.integrable.norm.mono' ?_ ?_
    · unfold F signedSquares
      fun_prop
    · exact ae_of_all _ fun ξ => by
        simp only [F, norm_mul, norm_exp_ofReal_mul_I, mul_one, le_refl]
  change ‖(∫ ξ, F ξ) - ∫ ξ, g ξ‖ ≤ _
  rw [← integral_sub hF g.integrable, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono (hF.sub g.integrable).norm ((g.integrable_pow_mul volume 2).const_mul _) ?_)
  intro ξ
  change ‖F ξ - g ξ‖ ≤ |k| * (‖ξ‖ ^ 2 * ‖g ξ‖)
  rw [show F ξ - g ξ = g ξ * (exp (I * (↑(k * signedSquares ε ξ) : ℂ)) - 1) by
    dsimp only [F]
    rw [mul_sub, mul_one, mul_comm I], norm_mul]
  calc
    _ ≤ ‖g ξ‖ * ‖k * signedSquares ε ξ‖ := by
      exact mul_le_mul_of_nonneg_left Real.norm_exp_I_mul_ofReal_sub_one_le (norm_nonneg _)
    _ = (|k| * |signedSquares ε ξ|) * ‖g ξ‖ := by rw [Real.norm_eq_abs, abs_mul, mul_comm]
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (abs_signedSquares_le hε ξ) (abs_nonneg _)) (norm_nonneg _)

/-- The signed diagonal quadratic model of multidimensional stationary phase. -/
theorem quadratic_phase : Specs.FourierAN06.Oscillatory.quadraticPhaseType := by
  intro d ε hε b hb hsupp
  let B := hsupp.toSchwartzMap hb
  let g : 𝓢(PhaseSpace d, ℂ) := 𝓕 B
  let M : ℝ := ∫ ξ, ‖ξ‖ ^ 2 * ‖g ξ‖
  have hb0 : b 0 = ∫ ξ, g ξ := by
    change B 0 = _
    simpa [g] using inverse_fourier B 0
  apply Asymptotics.IsBigO.of_bound ((2 * Real.pi) ^ ((d : ℝ) / 2) * (2 * Real.pi ^ 2 * M))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  let k : ℝ := -2 * Real.pi ^ 2 / L
  have hk : |k| = 2 * Real.pi ^ 2 / L := by
    have heq : k = -(2 * Real.pi ^ 2 / L) := by unfold k; ring
    rw [heq, abs_neg, abs_of_nonneg (by positivity)]
  have hphase (ξ : PhaseSpace d) :
      -2 * Real.pi ^ 2 * signedSquares ε ξ / L = k * signedSquares ε ξ := by
    unfold k
    ring
  have hfactor : ‖quadraticLeadingFactor ε L‖ = (2 * Real.pi / L) ^ ((d : ℝ) / 2) := by
    unfold quadraticLeadingFactor
    rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg (by positivity)]
  have hscale :
      (2 * Real.pi / L) ^ ((d : ℝ) / 2) * (|k| * M) =
        (2 * Real.pi) ^ ((d : ℝ) / 2) * (2 * Real.pi ^ 2 * M) * L ^ (-(d : ℝ) / 2 - 1) := by
    rw [hk, Real.div_rpow (by positivity) hL.le]
    calc
      _ = ((2 * Real.pi) ^ ((d : ℝ) / 2) * (2 * Real.pi ^ 2 * M)) *
            ((L ^ ((d : ℝ) / 2))⁻¹ * L⁻¹) := by ring
      _ = _ := by
        rw [← Real.rpow_neg hL.le, ← Real.rpow_neg_one L, ← Real.rpow_add hL]
        congr 2
        ring
  change ‖quadraticIntegral ε b L - quadraticLeadingFactor ε L * b 0‖ ≤ _
  have hexact := quadratic_phase_fourier d ε hε b hb hsupp L hL
  simp only [hphase] at hexact
  rw [hexact, hb0, ← mul_sub, norm_mul, hfactor,
    Real.norm_of_nonneg (Real.rpow_nonneg hL.le _), ← hscale]
  exact mul_le_mul_of_nonneg_left (fourierIntegral_error hε g k) (by positivity)

end
end FourierAN06.Oscillatory

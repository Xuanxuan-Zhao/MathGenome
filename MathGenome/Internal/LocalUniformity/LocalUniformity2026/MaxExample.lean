import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.MaxExample
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.MaxKernel

namespace LocalUniformity.MaxExample

open Complex Filter
open scoped Topology
open EulerSpec MaxKernelSpec MaxExampleSpec

open private term_vertical from MathGenome.Internal.LocalUniformity.LocalUniformity2026.MaxKernel

theorem twist_admissible : twistAdmissibleStatement := by
  intro L
  refine ⟨?_, ?_, by simp [archimedeanTwist]⟩
  · intro n _
    rw [archimedeanTwist, show ((↑(3 * L) : ℂ) * I * ↑(Real.log (n : ℝ))) =
      (↑((3 * L) * Real.log (n : ℝ)) : ℂ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I]
  · intro m n hm hn
    unfold archimedeanTwist
    rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity), ofReal_add, mul_add,
      exp_add]

theorem value : valueStatement := by
  intro L hL
  have hc : 1 < abscissa L := by
    unfold abscissa
    linarith [one_div_pos.mpr hL]
  have heq : dirichletSeries (archimedeanTwist (3 * L)) (vertical (abscissa L) (3 * L)) =
      riemannZeta (abscissa L : ℂ) := by
    rw [← LSeries_one_eq_riemannZeta (by simpa using hc)]
    apply tsum_congr
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    rw [term_vertical hn, LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn]
    simp only [Pi.one_apply, archimedeanTwist]
    rw [div_mul_eq_mul_div, ← exp_add]
    have hphase : ((↑(3 * L) : ℂ) * I * ↑(Real.log (n : ℝ))) +
        (↑(-Real.log (n : ℝ) * (3 * L)) : ℂ) * I = 0 := by
      push_cast
      ring
    rw [hphase, exp_zero]
  refine ⟨heq, ?_⟩
  rw [heq]
  nth_rw 1 [← re_add_im (riemannZeta (abscissa L : ℂ))]
  simp [riemannZeta_im_eq_zero_of_one_lt hc,
    abs_of_pos (riemannZeta_re_pos_of_one_lt hc)]

theorem size : sizeStatement := by
  obtain ⟨A, B, hA, hB, hζ⟩ := MaxKernel.zeta_real
  refine ⟨A, B, hA, hB, fun L hL ↦ ⟨?_, ?_⟩⟩
  · rw [(value L (by linarith)).2]
    exact (hζ L hL).1
  · rw [(value L (by linarith)).1]
    exact (hζ L hL).2

private theorem zeta_at_displacement :
    ∃ K > (0 : ℝ), ∀ L β : ℝ, 2 ≤ L → |β| ≤ L →
      ‖riemannZeta (vertical (abscissa L) (3 * L - β))‖ ≤ K * Real.log L := by
  obtain ⟨C, hC, hζ⟩ := MaxKernel.zeta_vertical
  refine ⟨C * (3 + 2 * Real.log 6), by positivity, fun L β hL hβ ↦ ?_⟩
  have hL₀ : 0 < L := by linarith
  have hβ' := abs_le.mp hβ
  have hv : 0 ≤ 3 * L - β := by linarith [hβ'.2]
  have hlog : Real.log (3 + |3 * L - β|) ≤ Real.log 6 + Real.log L := by
    rw [← Real.log_mul (by norm_num : (6 : ℝ) ≠ 0) hL₀.ne', abs_of_nonneg hv]
    exact Real.log_le_log (by positivity) (by linarith [hβ'.1])
  have hfrac : L / (1 + L * |3 * L - β|) ≤ 1 := by
    apply (div_le_one (by positivity)).2
    rw [abs_of_nonneg hv]
    have hmul := mul_le_mul_of_nonneg_left (show 1 ≤ 3 * L - β by linarith [hβ'.2]) hL₀.le
    linarith
  have hlogL : 1 / 2 ≤ Real.log L := by
    have h := Real.one_sub_inv_le_log_of_pos (show 0 < (2 : ℝ) by norm_num)
    norm_num at h
    exact h.trans (Real.log_le_log (by norm_num) hL)
  have hlog6 : 0 ≤ Real.log 6 := by positivity
  calc
    _ ≤ C * (Real.log (3 + |3 * L - β|) + L / (1 + L * |3 * L - β|)) := hζ L _ hL
    _ ≤ C * ((3 + 2 * Real.log 6) * Real.log L) := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      nlinarith [mul_nonneg hlog6 (show 0 ≤ Real.log L - 1 / 2 by linarith)]
    _ = _ := by ring

theorem product_bound : productBoundStatement := by
  obtain ⟨_, B, _, hB, hreal⟩ := MaxKernel.zeta_real
  obtain ⟨K, hK, hvertical⟩ := zeta_at_displacement
  refine ⟨B ^ (3 / 4 : ℝ) * K ^ (1 / 4 : ℝ), by positivity, fun L β hL hβ ↦ ?_⟩
  calc
    _ ≤ (B * L) ^ (3 / 4 : ℝ) * (K * Real.log L) ^ (1 / 4 : ℝ) := by
      gcongr
      · exact (hreal L hL).2
      · exact hvertical L β hL hβ
    _ = _ := by
      rw [Real.mul_rpow hB.le (by linarith), Real.mul_rpow hK.le (Real.log_nonneg (by linarith))]
      ring

theorem failure : failureStatement := by
  obtain ⟨A, _, hA, _, hreal⟩ := MaxKernel.zeta_real
  obtain ⟨K, hK, hvertical⟩ := zeta_at_displacement
  have ht : Tendsto (fun L : ℝ ↦ Real.log L / L) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  obtain ⟨M, hM⟩ := eventually_atTop.1 (ht.eventually_lt_const (show 0 < A / K by positivity))
  refine ⟨max 2 M, le_max_left _ _, fun L hL ↦ ?_⟩
  have hL₂ : 2 ≤ L := (le_max_left _ _).trans hL
  have hL₀ : 0 < L := by linarith
  refine ⟨by rw [abs_of_pos (by positivity)]; linarith,
    MaxKernel.maximizer_exists _ L (twist_admissible L).1 hL₂, fun β hβ ↦ ?_⟩
  have hratio := hM L ((le_max_right _ _).trans hL)
  change Real.log L / L < A / K at hratio
  have hsmall : K * Real.log L < A * L := by
    have h := (div_lt_div_iff₀ hL₀ hK).1 hratio
    linarith
  let Z := ‖riemannZeta (abscissa L : ℂ)‖
  have hZ : A * L ≤ Z := (hreal L hL₂).1.trans (re_le_norm _)
  have hZ₀ : 0 < Z := (mul_pos hA hL₀).trans_le hZ
  have hv : ‖riemannZeta (vertical (abscissa L) (3 * L - β))‖ < Z :=
    (hvertical L β hL₂ hβ.1).trans_lt (hsmall.trans_le hZ)
  rw [(value L hL₀).1]
  change Z ^ (3 / 4 : ℝ) * _ < Z
  calc
    _ < Z ^ (3 / 4 : ℝ) * Z ^ (1 / 4 : ℝ) :=
      mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (norm_nonneg _) hv (by norm_num)) (by positivity)
    _ = Z := by rw [← Real.rpow_add hZ₀, show (3 / 4 : ℝ) + 1 / 4 = 1 by norm_num,
                    Real.rpow_one]

end LocalUniformity.MaxExample

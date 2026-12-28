import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.ReplaceKernel
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.Cuts
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.C05_03
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.C01_09
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

noncomputable section
open MeasureTheory Real Set Metric Filter Function
open scoped ContDiff
namespace FourVolumeAnalysis.AN04

-- After multiplication by the polar Jacobian, the radial factor is δ² / (t + δ)².
private def weight (δ : ℝ) (z w : ℂ) :=
  δ^2 / (‖w-z‖ * (‖w-z‖ + δ)^2)

private lemma radialIntegral {δ : ℝ} (hd : 0 < δ) :
    (∫ r in Ioi (0 : ℝ), ((r + δ)^2)⁻¹) = δ⁻¹ := by
  have h := integral_Ioi_rpow_of_lt (a := -2) (by norm_num) hd
  rw [← integral_indicator measurableSet_Ioi, ← integral_add_right_eq_self _ δ] at h
  rw [← integral_indicator measurableSet_Ioi]
  convert h using 1
  · apply integral_congr_ae
    filter_upwards with r
    simp only [indicator, mem_Ioi, lt_add_iff_pos_left]
    split
    · rw [Real.rpow_neg (by linarith : 0 ≤ r + δ), Real.rpow_two]
    · rfl
  · norm_num [Real.rpow_neg hd.le]

private lemma weightIntegral {δ : ℝ} (hd : 0 < δ) (z : ℂ) :
    (∫ w, weight δ z w) = 2 * π * δ := by
  rw [← integral_add_right_eq_self _ z, ← Complex.integral_comp_polarCoord_symm,
    polarCoord_target, Measure.volume_eq_prod]
  trans ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
    (δ^2 * ((p.1 + δ)^2)⁻¹) * (1 : ℝ) ∂volume.prod volume
  · apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    intro p hp
    have hr : 0 < p.1 := hp.1
    simp only [weight, add_sub_cancel_right, Complex.norm_polarCoord_symm, abs_of_pos hr,
      smul_eq_mul]
    field_simp
  rw [setIntegral_prod_mul (fun r => δ^2 * ((r + δ)^2)⁻¹) (fun _ => (1 : ℝ)),
    integral_const_mul, radialIntegral hd, setIntegral_const,
    volume_real_Ioo_of_le (by linarith [pi_pos]), smul_eq_mul]
  field_simp
  ring

private lemma estimate {C δ t x : ℝ} (hc : 0 < C) (hd : 0 < δ) (ht : 0 < t)
    (hn : x ≤ C / δ + 1 / t) (hf : 20 * δ ≤ t → x ≤ C * δ^2 / t^3) :
    x ≤ (441 * (20 * C + 1)) * (δ^2 / (t * (t + δ)^2)) := by
  by_cases h : 20 * δ ≤ t
  · apply (hf h).trans
    have e : (t + δ)^2 ≤ (2*t)^2 := by gcongr; linarith
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left e hc.le, mul_pos hc (sq_pos_of_pos ht)]
  · apply hn.trans
    calc
      _ ≤ (20*C + 1) / t := by
        rw [add_div]
        refine add_le_add ?_ le_rfl
        rw [div_le_div_iff₀ hd ht]
        nlinarith
      _ ≤ _ := by
        have e : (t + δ)^2 ≤ (21*δ)^2 := by gcongr; linarith
        field_simp
        nlinarith

private lemma partitionBound {n : ℕ} {M : Fin n → Set ℂ}
    (hm : ∀ j, MeasurableSet (M j)) (hp : Pairwise (Disjoint on M))
    {δ C B : ℝ} (hd : 0 < δ) (hc : 0 < C) (hb : 0 ≤ B)
    (z : ℂ) (u : ℂ → ℂ) (hu : ∀ w, ‖u w‖ ≤ B)
    (r : Fin n → ℂ → ℂ)
    (hi : ∀ j, IntegrableOn (fun w => u w * r j w) (M j))
    (hg : Integrable (fun w => u w / (z-w)))
    (hn : ∀ j, ∀ w ∈ M j, ‖r j w‖ ≤ C / δ)
    (hf : ∀ j, ∀ w ∈ M j, 20 * δ ≤ ‖z-w‖ →
      ‖r j w - 1/(z-w)‖ ≤ C * δ^2 / ‖z-w‖^3) :
    ‖(∑ j, ∫ w in M j, u w * r j w) - ∫ w in ⋃ j, M j, u w / (z-w)‖ ≤
      B * (441 * (20*C+1)) * (2*π*δ) := by
  let A := 441 * (20*C+1)
  have hw : Integrable (weight δ z) := by
    apply Integrable.of_integral_ne_zero
    rw [weightIntegral hd]
    positivity
  have hq := hw.const_mul (B*A)
  rw [integral_iUnion_fintype hm hp (fun j => hg.integrableOn), ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j, ∫ w in M j, B*A * weight δ z w := by
      apply Finset.sum_le_sum
      intro j _
      rw [← integral_sub (hi j) hg.integrableOn]
      apply norm_integral_le_of_norm_le hq.integrableOn
      filter_upwards [ae_restrict_mem (hm j), Measure.ae_ne _ z] with w hw' hwz
      have ht := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hwz))
      have he := estimate hc hd ht (x := ‖r j w - 1/(z-w)‖)
        ((norm_sub_le ..).trans (add_le_add (hn j w hw') (by simp)))
        (hf j w hw')
      rw [show u w / (z-w) = u w * (1/(z-w)) by ring, ← mul_sub, norm_mul,
        mul_assoc B, weight, norm_sub_rev w]
      exact mul_le_mul (hu w) he (norm_nonneg _) hb
    _ ≤ _ := by
      rw [← integral_iUnion_fintype hm hp (fun j => hq.integrableOn)]
      refine (setIntegral_le_integral hq (Eventually.of_forall fun w => ?_)).trans ?_
      · change 0 ≤ B*A * weight δ z w
        unfold A weight
        positivity
      rw [integral_const_mul, weightIntegral hd]

private lemma greenInt {Φ : ℂ → ℂ} (h : ContDiff ℝ ∞ Φ) (hs : HasCompactSupport Φ)
    (z : ℂ) : Integrable (fun w => dbar Φ w / (z-w)) := by
  convert (AreaKernel.integrable_cauchyKernel_mul_dbar Φ h hs z).const_mul (π : ℂ) using 1
  ext w
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast pi_pos.ne'
  simp only [cauchyKernel, div_eq_mul_inv, mul_inv, one_mul]
  field_simp

theorem replaceKernel : Expected.replaceKernel := by
  classical
  obtain ⟨C, hc, kernel⟩ := C05_03.boundedKernel
  refine ⟨2 * (441 * (20*C+1)), by positivity, ?_⟩
  intro K hK hconn δ hd Φ hΦ hs hhol
  obtain ⟨n, M, a, b, E, hM, hp, data⟩ := exists_cuts K hK hconn δ hd Φ hΦ hs hhol
  have cuts := fun j => (data j).2.2.2
  have kernels := fun j => kernel δ (a j) (b j) (E j) hd (cuts j).1 (cuts j).2.1
    (cuts j).2.2.1 (cuts j).2.2.2.2.1 (cuts j).2.2.2.2.2.1 (cuts j).2.2.2.2.2.2
  choose G H c hk using kernels
  let U := ⋂ j, (E j)ᶜ
  have sub : ∀ j, U ⊆ (E j)ᶜ := fun j => iInter_subset _ j
  have inc : K ⊆ U := by
    intro z hz
    exact mem_iInter.mpr fun j => fun he => Set.disjoint_left.mp (cuts j).2.2.2.1 he hz
  let u := dbar Φ
  have hu : Continuous u := by
    have h := hΦ.continuous_fderiv (by simp)
    exact ((h.clm_apply continuous_const).add
      (continuous_const.mul (h.clm_apply continuous_const))).div_const _
  have int : ∀ j, ∀ f : ℂ → ℂ, Continuous f → IntegrableOn f (M j) := by
    intro j f hf
    exact (hf.continuousOn.integrableOn_compact (isCompact_closedBall (a j) (2*δ))).mono_set
      ((data j).2.1.trans ball_subset_closedBall)
  let r := fun j z w => G j z - (c j - w) * H j z
  let P := fun j z => ∫ w in M j, u w * r j z w
  have hP (j : Fin n) : DifferentiableOn ℂ (P j) U := by
    have eq : P j = fun z => (∫ w in M j, u w) * G j z -
        (∫ w in M j, u w * (c j - w)) * H j z := by
      funext z
      unfold P r
      rw [← integral_mul_const, ← integral_mul_const,
        ← integral_sub (int j _ (by fun_prop)) (int j _ (by fun_prop))]
      apply integral_congr_ae
      filter_upwards with w
      ring
    rw [eq]
    exact ((differentiableOn_const _).mul ((hk j).1.mono (sub j))).sub
      ((differentiableOn_const _).mul ((hk j).2.1.mono (sub j)))
  refine ⟨U, fun z => 1 / (π : ℂ) * ∑ j, P j z,
    isOpen_iInter_of_finite fun j => (cuts j).1.isClosed.isOpen_compl, inc,
    (differentiableOn_const _).mul (DifferentiableOn.fun_sum fun j _ => hP j), ?_⟩
  intro B hb hB z hz
  have hr := fun j w hw => (hk j).2.2 w ((data j).2.1 hw)
  have bound := partitionBound (fun j => (data j).1) hp hd hc hb z u hB
    (fun j => r j z) (fun j => int j _ (by unfold r; fun_prop)) (greenInt hΦ hs z)
    (fun j w hw => (hr j w hw).2.1 z (sub j (inc hz)))
    (fun j w hw => (hr j w hw).2.2 z)
  have eq : Φ z = 1 / (π : ℂ) * ∫ w in ⋃ j, M j, u w / (z-w) := by
    rw [hM, setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact C01_09.cauchyGreen hΦ hs z
    intro w hw
    simp [u, image_eq_zero_of_notMem_tsupport hw]
  rw [eq, ← mul_sub, norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos pi_pos]
  refine (mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ 1/π)).trans ?_
  apply le_of_eq
  field_simp

end FourVolumeAnalysis.AN04

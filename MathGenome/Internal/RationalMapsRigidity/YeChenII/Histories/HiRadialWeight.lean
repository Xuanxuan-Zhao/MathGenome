import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiRadialWeight
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

open MeasureTheory Set Filter
open scoped ENNReal Real

noncomputable section

namespace YeChenII

abbrev radialPoint : HiRadialWeightSpec.radialPoint_type := HiRadialWeightSpec.radialPoint
abbrev weightedDiskEnergy : HiRadialWeightSpec.weightedDiskEnergy_type :=
  HiRadialWeightSpec.weightedDiskEnergy
abbrev radialWeightProfile : HiRadialWeightSpec.radialWeightProfile_type :=
  HiRadialWeightSpec.radialWeightProfile

private abbrev outerRadii := Ioo (1 / 2 : ℝ) 1
private abbrev principalAngles := Ioo (-π) π

private theorem measurable_radialPoint : Measurable (fun p : ℝ × ℝ => radialPoint p.1 p.2) := by
  unfold radialPoint HiRadialWeightSpec.radialPoint
  fun_prop

private theorem radialPoint_periodic (r : ℝ) :
    Function.Periodic (radialPoint r) (2 * π) := by
  intro θ
  simp only [radialPoint, HiRadialWeightSpec.radialPoint, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  apply congrArg (fun w : ℂ => (r : ℂ) * w)
  exact Complex.exp_mul_I_periodic (θ : ℂ)

private theorem norm_radialPoint (r θ : ℝ) : ‖radialPoint r θ‖ = |r| := by
  simp [radialPoint, HiRadialWeightSpec.radialPoint, Complex.norm_exp_ofReal_mul_I]

private theorem radialPoint_mem_disk {r θ : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    radialPoint r θ ∈ DiskSpec.unitDisk := by
  change radialPoint r θ ∈ Metric.ball 0 1
  simpa [Metric.mem_ball, dist_zero_right, norm_radialPoint, abs_of_nonneg hr₀] using hr₁

private theorem polar_symm_eq_radialPoint (p : ℝ × ℝ) :
    Complex.polarCoord.symm p = radialPoint p.1 p.2 := by
  rw [Complex.polarCoord_symm_apply]
  simp [radialPoint, HiRadialWeightSpec.radialPoint, Complex.exp_mul_I]

private def sliceEnergy (H : ℂ → ℝ) (θ r : ℝ) : ℝ :=
  H (radialPoint r θ) ^ 2 * √(1 - r)

private def sliceMass (H : ℂ → ℝ) (θ : ℝ) : ℝ≥0∞ :=
  ∫⁻ r in outerRadii, ENNReal.ofReal (sliceEnergy H θ r)

private theorem measurable_sliceMass {H : ℂ → ℝ} (hH : Measurable H) :
    Measurable (sliceMass H) := by
  apply Measurable.lintegral_prod_right
  have hr := measurable_radialPoint.comp measurable_swap
  exact ((hH.comp hr).pow_const 2 |>.mul
    (Real.continuous_sqrt.measurable.comp (measurable_const.sub measurable_snd))).ennreal_ofReal

private theorem sliceEnergy_nonneg (H : ℂ → ℝ) (θ r : ℝ) : 0 ≤ sliceEnergy H θ r :=
  mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)

private theorem sliceMass_periodic (H : ℂ → ℝ) :
    Function.Periodic (sliceMass H) (2 * π) := by
  intro θ
  refine lintegral_congr fun r => ?_
  simp only [sliceEnergy, radialPoint_periodic r θ]

private theorem sliceEnergy_integrable {H : ℂ → ℝ} (hH : Measurable H) {θ : ℝ}
    (hθ : sliceMass H θ < ∞) : IntegrableOn (sliceEnergy H θ) outerRadii := by
  have hr : Measurable (fun r => radialPoint r θ) :=
    measurable_radialPoint.comp (measurable_id.prodMk measurable_const)
  have hm : Measurable (sliceEnergy H θ) :=
    ((hH.comp hr).pow_const 2).mul
      (Real.continuous_sqrt.measurable.comp (measurable_const.sub measurable_id))
  exact (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable
    (Eventually.of_forall (sliceEnergy_nonneg H θ))).1 hθ.ne

private theorem sliceMass_integral_bound {H : ℂ → ℝ}
    (hH : Measurable (DiskSpec.unitDisk.indicator H)) :
    (∫⁻ θ in principalAngles, sliceMass (DiskSpec.unitDisk.indicator H) θ) ≤
      2 * weightedDiskEnergy H := by
  let K : ℂ → ℝ := DiskSpec.unitDisk.indicator H
  let F : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (K z ^ 2 * √(1 - ‖z‖))
  have hF : Measurable F := by
    exact ((hH.pow_const 2).mul
      (Real.continuous_sqrt.measurable.comp (measurable_const.sub continuous_norm.measurable))).ennreal_ofReal
  have hd : MeasurableSet DiskSpec.unitDisk := Metric.isOpen_ball.measurableSet
  have harea : ∫⁻ z, F z = weightedDiskEnergy H := by
    rw [weightedDiskEnergy, HiRadialWeightSpec.weightedDiskEnergy, ← lintegral_indicator hd]
    refine lintegral_congr fun z => ?_
    by_cases hz : z ∈ DiskSpec.unitDisk
    · simp [F, K, hz]
    · simp [F, K, hz]
  have hcomp : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal p.1 * F (Complex.polarCoord.symm p)) := by
    simp_rw [polar_symm_eq_radialPoint]
    exact measurable_fst.ennreal_ofReal.mul (hF.comp measurable_radialPoint)
  let f : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal p.1 * F (Complex.polarCoord.symm p)
  have hpolar : (∫⁻ p in Complex.polarCoord.target, f p) = weightedDiskEnergy H := by
    simpa only [f, smul_eq_mul, harea, Complex.polarCoord_target, polarCoord_target] using Complex.lintegral_comp_polarCoord_symm F
  have hinner : (∫⁻ p in outerRadii ×ˢ principalAngles, f p) ≤ weightedDiskEnergy H := by
    rw [← hpolar]
    apply lintegral_mono_set
    rw [Complex.polarCoord_target]
    exact Set.prod_mono (fun _ hr => lt_trans (by norm_num) hr.1) Subset.rfl
  change (∫⁻ p in outerRadii ×ˢ principalAngles, f p ∂volume.prod volume) ≤ _ at hinner
  rw [setLIntegral_prod_symm f hcomp.aemeasurable] at hinner
  calc
    (∫⁻ θ in principalAngles, sliceMass K θ) ≤
        ∫⁻ θ in principalAngles, 2 * (∫⁻ r in outerRadii, f (r, θ)) := by
      apply lintegral_mono
      intro θ
      change sliceMass K θ ≤ 2 * (∫⁻ r in outerRadii, f (r, θ))
      rw [← lintegral_const_mul' _ _ (by simp), sliceMass]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with r hr
      have hr₀ : 0 ≤ r := le_trans (by norm_num) hr.1.le
      have hr₂ : (1 : ℝ≥0∞) ≤ 2 * ENNReal.ofReal r := by
        rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        exact ENNReal.one_le_ofReal.mpr (by linarith [hr.1])
      have hn : ‖radialPoint r θ‖ = r := by rw [norm_radialPoint, abs_of_nonneg hr₀]
      rw [show f (r, θ) = ENNReal.ofReal r * F (radialPoint r θ) by
        simp only [f, polar_symm_eq_radialPoint]]
      rw [← mul_assoc]
      have hm := mul_le_mul_right hr₂ (F (radialPoint r θ))
      rw [mul_one, mul_comm (F (radialPoint r θ))] at hm
      simpa only [F, hn, sliceEnergy] using hm
    _ = 2 * (∫⁻ θ in principalAngles, ∫⁻ r in outerRadii, f (r, θ)) :=
      lintegral_const_mul' _ _ (by simp)
    _ ≤ 2 * weightedDiskEnergy H := by gcongr


private theorem periodic_ae_of_period {P : ℝ → Prop} {T a : ℝ} (hT : 0 < T)
    (hP : Function.Periodic P T) (h : ∀ᵐ θ ∂volume.restrict (Ioc a (a + T)), P θ) :
    ∀ᵐ θ ∂volume, P θ := by
  have hbase := (ae_restrict_iff' measurableSet_Ioc).1 h
  have hshift (n : ℤ) : ∀ᵐ θ ∂volume, θ + n • T ∈ Ioc a (a + T) → P (θ + n • T) := by
    have hp := (measurePreserving_add_left (volume : Measure ℝ) (n • T)).quasiMeasurePreserving
    simpa only [add_comm (n • T)] using hp.ae hbase
  filter_upwards [ae_all_iff.2 hshift] with θ hθ
  obtain ⟨n, hn, _⟩ := existsUnique_add_zsmul_mem_Ioc hT θ a
  simpa only [hP.zsmul n θ] using hθ n hn

private theorem profile_eq_indicator (H : ℂ → ℝ) (θ : ℝ) :
    radialWeightProfile H θ = radialWeightProfile (DiskSpec.unitDisk.indicator H) θ := by
  unfold radialWeightProfile HiRadialWeightSpec.radialWeightProfile
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  have hz : radialPoint r θ ∈ DiskSpec.unitDisk :=
    radialPoint_mem_disk (le_trans (by norm_num) hr.1.le) hr.2
  rw [Set.indicator_of_mem hz]

private theorem profile_periodic (H : ℂ → ℝ) :
    Function.Periodic (fun θ => radialWeightProfile H θ ^ 2) (2 * π) := by
  intro θ
  simp only [radialWeightProfile, HiRadialWeightSpec.radialWeightProfile, radialPoint_periodic _ θ]

private theorem profile_sq_eq_mass {H : ℂ → ℝ} (hH : Measurable H) {θ : ℝ}
    (hθ : sliceMass H θ < ∞) : radialWeightProfile H θ ^ 2 = (sliceMass H θ).toReal := by
  have hnn : 0 ≤ᵐ[volume.restrict outerRadii] sliceEnergy H θ :=
    Eventually.of_forall (sliceEnergy_nonneg H θ)
  have hnonneg := integral_nonneg_of_ae hnn
  change √(∫ r in outerRadii, sliceEnergy H θ r) ^ 2 = _
  rw [Real.sq_sqrt hnonneg, sliceMass,
    ← ofReal_integral_eq_lintegral_ofReal (sliceEnergy_integrable hH hθ) hnn,
    ENNReal.toReal_ofReal hnonneg]

private theorem inverse_weight_integral {t : ℝ} (ht : t < 1) :
    IntegrableOn (fun r => (1 - r) ^ (-1 / 2 : ℝ)) (Ioo t 1) ∧
    (∫ r in Ioo t 1, (1 - r) ^ (-1 / 2 : ℝ)) = 2 * √(1 - t) := by
  have hi : IntervalIntegrable (fun x : ℝ => x ^ (-1 / 2 : ℝ)) volume 0 (1 - t) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hr : IntervalIntegrable (fun r => (1 - r) ^ (-1 / 2 : ℝ)) volume t 1 := by
    simpa using (hi.comp_sub_left 1).symm
  refine ⟨hr.1.mono_set Ioo_subset_Ioc_self, ?_⟩
  rw [Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume))]
  rw [← intervalIntegral.integral_of_le ht.le,
    intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ (-1 / 2 : ℝ)),
    sub_self, integral_rpow (Or.inl (by norm_num)), Real.sqrt_eq_rpow]
  norm_num [Real.zero_rpow]
  ring

private theorem radial_tail_bound {H : ℂ → ℝ} (hH : Measurable H) (hn : ∀ z, 0 ≤ H z)
    {θ : ℝ} (hmass : sliceMass H θ < ∞) {t : ℝ} (ht : t ∈ Ico (1 / 2 : ℝ) 1) :
    IntegrableOn (fun r => H (radialPoint r θ)) (Ioo t 1) ∧
    (∫ r in Ioo t 1, H (radialPoint r θ)) ≤
      √(2 : ℝ) * (1 - t) ^ (1 / 4 : ℝ) * radialWeightProfile H θ := by
  let w : ℝ → ℝ := fun r => √(√(1 - r))
  let f : ℝ → ℝ := fun r => H (radialPoint r θ) * w r
  let g : ℝ → ℝ := fun r => (w r)⁻¹
  let μ : Measure ℝ := volume.restrict (Ioo t 1)
  have hsub : Ioo t 1 ⊆ outerRadii := fun _ hr => ⟨ht.1.trans_lt hr.1, hr.2⟩
  have hw : ∀ r ∈ Ioo t 1, 0 < w r :=
    fun r hr => Real.sqrt_pos.2 (Real.sqrt_pos.2 (sub_pos.2 hr.2))
  have hf_sq (r : ℝ) : f r ^ 2 = sliceEnergy H θ r := by
    rw [show f r = H (radialPoint r θ) * w r from rfl, mul_pow]
    simp [w, sliceEnergy, Real.sq_sqrt (Real.sqrt_nonneg _)]
  have hg_sq : EqOn (fun r => g r ^ 2) (fun r => (1 - r) ^ (-1 / 2 : ℝ)) (Ioo t 1) := by
    intro r hr
    change ((w r)⁻¹) ^ 2 = (1 - r) ^ (-1 / 2 : ℝ)
    rw [inv_pow, show w r ^ 2 = √(1 - r) from Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sqrt_eq_rpow, show (-1 / 2 : ℝ) = -(1 / 2) by ring,
      Real.rpow_neg (sub_nonneg.2 hr.2.le)]
  have hf_int := sliceEnergy_integrable hH hmass
  have hf : MemLp f 2 μ := by
    apply (memLp_two_iff_integrable_sq ?_).2
    · change IntegrableOn (fun r => f r ^ 2) (Ioo t 1)
      simpa only [hf_sq] using hf_int.mono_set hsub
    · have hr : Measurable (fun r => radialPoint r θ) :=
        measurable_radialPoint.comp (measurable_id.prodMk measurable_const)
      exact ((hH.comp hr).mul (by fun_prop : Measurable w)).aestronglyMeasurable
  obtain ⟨hg_int, hg_integral⟩ := inverse_weight_integral ht.2
  have hg : MemLp g 2 μ := by
    apply (memLp_two_iff_integrable_sq ?_).2
    · exact hg_int.congr_fun hg_sq.symm measurableSet_Ioo
    · exact (by fun_prop : Measurable g).aestronglyMeasurable
  have hfg : EqOn (fun r => f r * g r) (fun r => H (radialPoint r θ)) (Ioo t 1) := by
    intro r hr
    change H (radialPoint r θ) * w r * (w r)⁻¹ = _
    rw [mul_assoc, mul_inv_cancel₀ (hw r hr).ne', mul_one]
  have hfi : IntegrableOn (fun r => f r * g r) (Ioo t 1) := by
    exact memLp_one_iff_integrable.1 (hf.mul hg)
  refine ⟨hfi.congr_fun hfg measurableSet_Ioo, ?_⟩
  have hf_nonneg : 0 ≤ᵐ[μ] f := Eventually.of_forall fun r =>
    mul_nonneg (hn _) (Real.sqrt_nonneg _)
  have hg_nonneg : 0 ≤ᵐ[μ] g := Eventually.of_forall fun _ =>
    inv_nonneg.2 (Real.sqrt_nonneg _)
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    hf_nonneg hg_nonneg (by simpa using hf) (by simpa using hg)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hcs
  change (∫ r in Ioo t 1, f r * g r) ≤
    √(∫ r in Ioo t 1, f r ^ 2) * √(∫ r in Ioo t 1, g r ^ 2) at hcs
  rw [setIntegral_congr_fun measurableSet_Ioo hfg,
    setIntegral_congr_fun measurableSet_Ioo hg_sq, hg_integral] at hcs
  have hweight : √(2 * √(1 - t)) = √(2 : ℝ) * (1 - t) ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ))]
    congr 1
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (sub_nonneg.2 ht.2.le)]
    congr 1
    norm_num
  have hslice : (∫ r in Ioo t 1, f r ^ 2) ≤ ∫ r in outerRadii, sliceEnergy H θ r := by
    simp only [hf_sq]
    exact setIntegral_mono_set hf_int (Eventually.of_forall (sliceEnergy_nonneg H θ))
      (Eventually.of_forall hsub)
  rw [hweight] at hcs
  apply hcs.trans
  rw [mul_comm (√(2 : ℝ) * _)]
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hslice)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (sub_nonneg.2 ht.2.le) _))


/-- Finite weighted disk energy controls the angular square integral and the radial tails. -/
theorem radialWeightBound : HiRadialWeightSpec.radialWeightBound_type := by
  intro H hH hn hE
  let K := DiskSpec.unitDisk.indicator H
  have hKn (z : ℂ) : 0 ≤ K z := by
    by_cases hz : z ∈ DiskSpec.unitDisk
    · simpa [K, hz] using hn z hz
    · simp [K, hz]
  have hT : 0 < 2 * π := mul_pos (by norm_num) Real.pi_pos
  have hperiodEnd : -π + 2 * π = π := by ring
  have hm := measurable_sliceMass hH
  have hB := sliceMass_integral_bound hH
  have hbound : (∫⁻ θ in Ioc (-π) (-π + 2 * π), sliceMass K θ) ≤
      2 * weightedDiskEnergy H := by
    rw [hperiodEnd, ← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume))]
    exact hB
  have hfin := hbound.trans_lt (ENNReal.mul_lt_top (by simp) hE)
  have hlocal := ae_lt_top hm hfin.ne
  have hgood : ∀ᵐ θ ∂volume, sliceMass K θ < ∞ :=
    periodic_ae_of_period hT (fun θ => congrArg (fun x : ℝ≥0∞ => x < ∞)
      (sliceMass_periodic K θ)) hlocal
  constructor
  · have hprofile : (fun θ => radialWeightProfile H θ ^ 2) =ᵐ[volume.restrict
        (Ioc (-π) (-π + 2 * π))] (fun θ => (sliceMass K θ).toReal) := by
      filter_upwards [hlocal] with θ hθ
      rw [profile_eq_indicator H θ]
      exact profile_sq_eq_mass hH hθ
    have hInt : IntervalIntegrable (fun θ => radialWeightProfile H θ ^ 2) volume
        (-π) (-π + 2 * π) := by
      apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : -π ≤ -π + 2 * π)).2
      exact (integrable_toReal_of_lintegral_ne_top hm.aemeasurable hfin.ne).congr hprofile.symm
    intro a
    have hInt' := (profile_periodic H).intervalIntegrable hT.ne' hInt a (a + 2 * π)
    refine ⟨hInt'.1, ?_⟩
    rw [← intervalIntegral.integral_of_le (by linarith : a ≤ a + 2 * π),
      (profile_periodic H).intervalIntegral_add_eq a (-π),
      intervalIntegral.integral_of_le (by linarith : -π ≤ -π + 2 * π),
      integral_congr_ae hprofile, integral_toReal hm.aemeasurable hlocal]
    have hb' := ENNReal.toReal_mono (ENNReal.mul_lt_top (by simp) hE).ne hbound
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofNat] using hb'
  · filter_upwards [hgood] with θ hθ
    intro t ht
    obtain ⟨hi, hb⟩ := radial_tail_bound hH hKn hθ ht
    have heq : EqOn (fun r => K (radialPoint r θ)) (fun r => H (radialPoint r θ)) (Ioo t 1) := by
      intro r hr
      exact Set.indicator_of_mem
        (radialPoint_mem_disk (by linarith [ht.1, hr.1]) hr.2) H
    refine ⟨hi.congr_fun heq measurableSet_Ioo, ?_⟩
    change (∫ r in Ioo t 1, H (radialPoint r θ)) ≤
      √(2 : ℝ) * (1 - t) ^ (1 / 4 : ℝ) * radialWeightProfile H θ
    rw [profile_eq_indicator H θ, ← setIntegral_congr_fun measurableSet_Ioo heq]
    exact hb

/-- A countable family admits one full-measure set of directions for all its tail estimates. -/
theorem radialWeightBound_countable : HiRadialWeightSpec.radialWeightBound_countable_type := by
  intro ι _ H hH hn hE
  exact ae_all_iff.2 fun i => (radialWeightBound (H i) (hH i) (hn i) (hE i)).2

end YeChenII

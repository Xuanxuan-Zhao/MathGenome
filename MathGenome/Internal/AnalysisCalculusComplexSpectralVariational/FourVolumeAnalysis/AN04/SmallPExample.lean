import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.CircleMeasure
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.SmallPExample
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
open MeasureTheory Filter Set
open scoped Real Topology
namespace FourVolumeAnalysis.AN04.SmallPExample
open HardySpec

private abbrev F : Disk → ℂ := fun z => (1 - (z : ℂ))⁻¹

private lemma ext_eq {z : ℂ} (hz : z ∈ disk) : extend F z = (1 - z)⁻¹ := by
  simp [HardySpec.extend, ExpandedFA.PartIV.HardyDiskSpec.zeroExtend, hz, F]

private lemma eta_real (x : ℝ) : η x = Complex.exp (Complex.I * x) := by
  change Hardy.η _ = _
  rw [← CircleMeasure.coe_circleEquiv, CircleMeasure.circleEquiv_real, mul_comm]
  rfl

private lemma eta_norm (t : HardySpec.Circle) : ‖η t‖ = 1 := by
  change ‖Hardy.η _‖ = _
  rw [← CircleMeasure.coe_circleEquiv]
  simp

private lemma radial_eq (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) (t : HardySpec.Circle) :
    radial F r t = (1 - (r : ℂ) * η t)⁻¹ := by
  apply ext_eq
  simpa [disk, ExpandedFA.PartIV.HardyDiskSpec.disk, norm_mul, eta_norm,
    abs_of_pos hr.1] using hr.2

theorem boundary : SmallPExampleSpec.boundary := by
  intro t ht A _
  have h : ContinuousAt (fun z : ℂ => (1 - z)⁻¹) (η t) :=
    (continuousAt_const.sub continuousAt_id).inv₀ (sub_ne_zero.mpr ht.symm)
  exact (h.tendsto.mono_left nhdsWithin_le_nhds).congr'
    (eventually_mem_nhdsWithin.mono fun _ hz => (ext_eq hz.1).symm)

theorem boundary_ae : SmallPExampleSpec.boundary_ae := by
  have hne : ∀ᵐ t ∂dm, t ≠ CircleMeasure.circleEquiv.symm 1 := by
    rw [ae_iff]
    simp [dm]
    have hv : volume ({0} : Set HardySpec.Circle) = 0 := by
      rw [← Metric.closedBall_zero, AddCircle.volume_closedBall]
      simp [min_eq_right (by positivity : 0 ≤ 2 * π)]
    rw [AddCircle.volume_eq_smul_haarAddCircle, Measure.smul_apply, smul_eq_mul] at hv
    exact (mul_eq_zero.mp hv).resolve_left (by positivity)
  filter_upwards [hne] with t ht
  have hη : η t ≠ 1 := by
    intro he
    apply ht
    apply CircleMeasure.circleEquiv.injective
    rw [Homeomorph.apply_symm_apply]
    apply Subtype.ext
    rw [CircleMeasure.coe_circleEquiv]
    exact he
  refine ⟨boundary t hη, ?_⟩
  have h : Tendsto (fun n => radial F (Hardy.radius n) t) atTop (𝓝 (1 - η t)⁻¹) := by
    simp_rw [fun n => radial_eq _ (Hardy.radius_mem n) t]
    have hr := Complex.continuous_ofReal.continuousAt.tendsto.comp
      (Hardy.radius_tendsto.mono_right nhdsWithin_le_nhds)
    have hm := hr.mul (tendsto_const_nhds (x := η t))
    simp only [Complex.ofReal_one, one_mul] at hm
    exact (tendsto_const_nhds.sub hm).inv₀ (sub_ne_zero.mpr hη.symm)
  unfold HardySpec.star
  split
  · rename_i hw
    exact tendsto_nhds_unique hw.choose_spec h
  · exact False.elim (by rename_i hn; exact hn ⟨_, h⟩)

private lemma chord (x : ℝ) (hx : |x| ≤ π) :
    2 / π * |x| ≤ ‖1 - η x‖ := by
  rw [eta_real, norm_sub_rev, Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hs := Real.mul_abs_le_abs_sin (x := x / 2)
    (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hs
  linarith

theorem not_integrable : SmallPExampleSpec.not_integrable := by
  intro h
  have hv : Integrable (fun t => (1 - η t)⁻¹) volume := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    exact h.smul_measure ENNReal.ofReal_ne_top
  have hi := ((AddCircle.measurePreserving_mk (2 * π) 0).integrable_comp
    hv.aestronglyMeasurable).mpr hv
  have hi' : IntegrableOn (fun x : ℝ => (1 - η x)⁻¹) (Ioo 0 π) :=
    hi.mono_measure (Measure.restrict_mono (by
      intro x hx
      exact ⟨hx.1, by linarith [hx.2, Real.pi_pos]⟩) le_rfl)
  have hb : IntegrableOn (fun x : ℝ => x ^ (-1 : ℝ)) (Ioo 0 π) := by
    apply hi'.norm.mono' (by simp_rw [Real.rpow_neg_one]; fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    simp only [Real.rpow_neg_one, norm_inv, Real.norm_eq_abs, abs_of_pos hx.1]
    have hp := chord x (by rw [abs_of_pos hx.1]; exact hx.2.le)
    have hp' : 0 < ‖1 - η x‖ := lt_of_lt_of_le (by have := hx.1; positivity) hp
    apply inv_anti₀ hp'
    rw [eta_real, norm_sub_rev]
    simpa [Real.norm_eq_abs, abs_of_pos hx.1] using (Real.norm_exp_I_mul_ofReal_sub_one_le (x := x))
  exact (lt_irrefl _ ((intervalIntegral.integrableOn_Ioo_rpow_iff Real.pi_pos).mp hb))

private lemma bound (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) (x : ℝ)
    (hx : |x| ≤ π) (h0 : x ≠ 0) : ‖radial F r x‖ ≤ π / |x| := by
  let z := (r : ℂ) * η x
  have hz : ‖z‖ = r := by simp [z, eta_norm, abs_of_pos hr.1]
  have hdist : ‖z - η x‖ = 1 - r := by
    rw [show z - η x = ((r : ℂ) - 1) * η x by unfold z; ring,
      norm_mul, eta_norm, mul_one, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hr.2)]
    ring
  have h1 := norm_sub_norm_le (1 : ℂ) z
  rw [norm_one, hz] at h1
  have h2 := dist_triangle (1 : ℂ) z (η x)
  simp only [dist_eq_norm] at h2
  rw [hdist] at h2
  have h3 := chord x hx
  rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos] at h3
  have h4 : |x| ≤ π * ‖1 - z‖ := by
    nlinarith [mul_le_mul_of_nonneg_right h2 Real.pi_pos.le,
      mul_le_mul_of_nonneg_right h1 Real.pi_pos.le]
  rw [radial_eq _ hr, norm_inv]
  change ‖1 - z‖⁻¹ ≤ _
  rw [← one_div, div_le_div_iff₀ (by linarith [hr.2] : 0 < ‖1 - z‖) (abs_pos.mpr h0),
    one_mul]
  exact h4

private lemma majorant (p : ℝ) (hp : p < 1) :
    IntegrableOn (fun x : ℝ => π ^ p * |x| ^ (-p)) (Ioc (-π) π) := by
  apply IntegrableOn.mono_set (t := Metric.ball (0 : ℝ) (π + 1))
  · apply integrableOn_ball_of_norm_le_rpow (C := π ^ p) (α := p)
      (by simp) (by simpa using hp)
    · filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ π ^ p * |x| ^ (-p)),
        Real.norm_eq_abs]
    · apply Measurable.aestronglyMeasurable; fun_prop
  · intro x hx
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩

private lemma power_bound (p : ℝ) (hp : 0 < p) (hp' : p < 1)
    (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
    powerMean p F r ≤ (2 * π)⁻¹ *
      ∫ x in Ioc (-π) π, π ^ p * |x| ^ (-p) := by
  rw [powerMean, dm, AddCircle.integral_haarAddCircle,
    ← AddCircle.integral_preimage (2 * π) (-π), smul_eq_mul,
    show -π + 2 * π = π by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => Real.rpow_nonneg
    (norm_nonneg _) _) (majorant p hp')
  have hn : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff]
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hn] with x hx hx0
  have h := bound r hr x (abs_le.mpr ⟨hx.1.le, hx.2⟩) hx0
  have h' := Real.rpow_le_rpow (norm_nonneg _) h hp.le
  rwa [Real.div_rpow Real.pi_pos.le (abs_nonneg _), div_eq_mul_inv,
    ← Real.rpow_neg (abs_nonneg _)] at h'

theorem mem_Hp : SmallPExampleSpec.mem_Hp := by
  intro p hp hp'
  refine ⟨hp, ?_, ?_⟩
  · have hd : DifferentiableOn ℂ (fun z : ℂ => (1 - z)⁻¹) disk := by
      apply ((differentiable_const (1 : ℂ)).sub differentiable_id).differentiableOn.inv
      intro z hz
      apply sub_ne_zero.mpr
      change (1 : ℂ) ≠ z
      rintro rfl
      simp [disk, ExpandedFA.PartIV.HardyDiskSpec.disk] at hz
    exact hd.congr fun _ hz => ext_eq hz
  · refine ⟨((2 * π)⁻¹ * ∫ x in Ioc (-π) π, π ^ p * |x| ^ (-p)) ^ (1 / p), ?_⟩
    intro r hr
    exact Real.rpow_le_rpow (integral_nonneg fun t => Real.rpow_nonneg (norm_nonneg _) _)
      (power_bound p hp hp' r hr) (by positivity)

end FourVolumeAnalysis.AN04.SmallPExample

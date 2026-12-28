import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.SmallPExample
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.D01_11

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ENNReal Real
namespace FourVolumeAnalysis.AN04.Endpoint
open HardySpec EndpointSpec

private lemma eta_norm (t : HardySpec.Circle) : ‖η t‖ = 1 := by
  simp [η]

private lemma away {z : ℂ} (hz : z ∈ disk) : z ≠ 1 := by
  rintro rfl
  simp [disk, ExpandedFA.PartIV.HardyDiskSpec.disk] at hz

private lemma diff {z : ℂ} (hz : z ≠ 1) : DifferentiableAt ℂ S z := by
  have hn := sub_ne_zero.mpr hz.symm
  unfold S
  fun_prop (disch := assumption)

private lemma ext_eq {z : ℂ} (hz : z ∈ disk) : extend innerDisk z = S z := by
  simp [HardySpec.extend, ExpandedFA.PartIV.HardyDiskSpec.zeroExtend, hz, innerDisk]

private lemma modulus (z : ℂ) :
    ‖S z‖ = Real.exp (-((1 - ‖z‖ ^ 2) / Complex.normSq (1 - z))) := by
  rw [S, Complex.norm_exp, Complex.neg_re, Complex.div_re, ← add_div, Complex.sq_norm]
  simp only [Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.normSq_apply]
  ring_nf

private lemma bounded (z : Disk) : ‖innerDisk z‖ ≤ 1 := by
  have hz : ‖(z : ℂ)‖ < 1 := by
    simpa [disk, ExpandedFA.PartIV.HardyDiskSpec.disk] using z.property
  rw [innerDisk, modulus, Real.exp_le_one_iff]
  exact neg_nonpos.mpr (div_nonneg (by nlinarith [norm_nonneg (z : ℂ)]) (Complex.normSq_nonneg _))

private lemma inside {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (t : HardySpec.Circle) :
    (r : ℂ) * η t ∈ disk := by
  simpa [disk, ExpandedFA.PartIV.HardyDiskSpec.disk, norm_mul, eta_norm, abs_of_pos hr.1]
    using hr.2

private lemma trace_at (t : HardySpec.Circle) (ht : η t ≠ 1) :
    ContinuousAt S (η t) ∧ NTLimit innerDisk t (S (η t)) ∧ ‖S (η t)‖ = 1 := by
  have hc := (diff ht).continuousAt
  refine ⟨hc, ?_, by simp [modulus, eta_norm]⟩
  intro A _
  exact (hc.tendsto.mono_left nhdsWithin_le_nhds).congr'
    (eventually_mem_nhdsWithin.mono fun _ hz => (ext_eq hz.1).symm)

private lemma trace_ae : ∀ᵐ t ∂dm, HardySpec.star innerDisk t = S (η t) ∧
    NTLimit innerDisk t (HardySpec.star innerDisk t) ∧
    ‖HardySpec.star innerDisk t‖ = 1 := by
  have hne : ∀ᵐ t ∂dm, t ≠ (0 : HardySpec.Circle) := by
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
    apply Subtype.ext
    rw [CircleMeasure.coe_circleEquiv, CircleMeasure.coe_circleEquiv]
    simpa [Hardy.η, η] using he
  obtain ⟨hc, hn, hu⟩ := trace_at t hη
  have hr := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (Hardy.radius_tendsto.mono_right nhdsWithin_le_nhds)
  have hm := hr.mul (tendsto_const_nhds (x := η t))
  simp only [Complex.ofReal_one, one_mul] at hm
  have h : Tendsto (fun n => radial innerDisk (radius n) t) atTop (𝓝 (S (η t))) :=
    (hc.tendsto.comp hm).congr (fun n => (ext_eq (inside (Hardy.radius_mem n) t)).symm)
  have hs : HardySpec.star innerDisk t = S (η t) := by
    unfold HardySpec.star
    have hw : ∃ w, Tendsto (fun n => radial innerDisk (radius n) t) atTop (𝓝 w) := ⟨_, h⟩
    rw [dite_eq_left hw]
    exact tendsto_nhds_unique hw.choose_spec h
  rw [hs]
  exact ⟨rfl, hn, hu⟩

private lemma measurable_S : Measurable S := by
  unfold S
  fun_prop

private lemma star_mem : MemLp (HardySpec.star innerDisk) ∞ dm := by
  have he : Continuous η := (fourier 1).continuous
  apply memLp_top_of_bound _ 1
  · exact trace_ae.mono fun _ ht => ht.2.2.le
  · exact (measurable_S.comp he.measurable).aestronglyMeasurable.congr
      (trace_ae.mono fun _ ht => ht.1.symm)

private lemma radial_mem (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
    MemLp (radial innerDisk r) ∞ dm := by
  have he : Continuous η := (fourier 1).continuous
  have heq : radial innerDisk r = fun t => S ((r : ℂ) * η t) :=
    funext fun t => ext_eq (inside hr t)
  rw [heq]
  exact memLp_top_of_bound (measurable_S.comp (measurable_const.mul he.measurable)).aestronglyMeasurable
    1 (ae_of_all _ fun t => bounded ⟨_, inside hr t⟩)

-- A continuous lower bound that holds almost everywhere holds at the missing
-- point too, since every open neighborhood there has positive Haar measure.
theorem gap (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
    ENNReal.ofReal (1 - ‖S r‖) ≤
      boundaryNorm ∞ (radial innerDisk r - HardySpec.star innerDisk) := by
  let g := radial innerDisk r - HardySpec.star innerDisk
  let b := fun t : HardySpec.Circle => ENNReal.ofReal (1 - ‖S ((r : ℂ) * η t)‖)
  have hc : Continuous b := by
    have he : Continuous η := (fourier 1).continuous
    have hs : Continuous (fun t => S ((r : ℂ) * η t)) := by
      apply continuous_iff_continuousAt.mpr
      intro t
      exact (diff (away (inside hr t))).continuousAt.comp (f := fun s => (r : ℂ) * η s) (x := t)
        (continuous_const.mul he).continuousAt
    exact ENNReal.continuous_ofReal.comp (continuous_const.sub hs.norm)
  have hb : ∀ᵐ t ∂dm, b t ≤ boundaryNorm ∞ g := by
    filter_upwards [trace_ae, enorm_ae_le_eLpNormEssSup g dm] with t ht hg
    refine le_trans ?_ (hg.trans eLpNormEssSup_le_eLpNorm_top)
    rw [← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    change 1 - ‖S ((r : ℂ) * η t)‖ ≤ ‖radial innerDisk r t - HardySpec.star innerDisk t‖
    rw [← ext_eq (inside hr t), ← ht.2.2, norm_sub_rev]
    exact norm_sub_norm_le _ _
  have : Measure.IsOpenPosMeasure dm := by unfold dm; infer_instance
  have h0 : b 0 ≤ boundaryNorm ∞ g :=
    closure_minimal (Subset.refl _) (isClosed_le hc continuous_const)
      (Measure.dense_of_ae hb 0)
  simpa [b, η, g] using h0

theorem gap_limit : Tendsto (fun r : ℝ => 1 - ‖S r‖) (𝓝[<] 1) (𝓝 1) := by
  have h : Tendsto (fun r : ℝ => r) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
  have hd : Tendsto (fun r : ℝ => 1 - r) (𝓝[<] 1) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h
    · filter_upwards [self_mem_nhdsWithin] with r hr using show 0 < 1 - r from sub_pos.mpr hr
  have ht := Tendsto.pos_mul_atTop (by norm_num : (0 : ℝ) < 1 + 1)
    ((tendsto_const_nhds (x := (1 : ℝ))).add h) (tendsto_inv_nhdsGT_zero.comp hd)
  have hz : Tendsto (fun r : ℝ => ‖S r‖) (𝓝[<] 1) (𝓝 0) := by
    convert Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht) using 1
    ext r
    rw [S, Complex.norm_exp, Complex.neg_re, ← Complex.ofReal_one, ← Complex.ofReal_add,
      ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.ofReal_re, div_eq_mul_inv]
    rfl
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hz

theorem endpoints : EndpointSpec.endpoints := by
  have hd : DifferentiableOn ℂ S disk :=
    fun _ hz => (diff (away hz)).differentiableWithinAt
  refine ⟨SmallPExample.mem_Hp, SmallPExample.boundary_ae, SmallPExample.not_integrable,
    ⟨hd.congr (fun _ hz => ext_eq hz), 1, bounded⟩, bounded, trace_at, trace_ae.mono (fun _ ht => ht.2),
    star_mem, radial_mem,
    gap, gap_limit, ?_⟩
  intro h
  have bad := le_of_tendsto_of_tendsto (ENNReal.tendsto_ofReal gap_limit) h
    (show ∀ᶠ (r : ℝ) in 𝓝[<] (1 : ℝ), ENNReal.ofReal (1 - ‖S r‖) ≤
      boundaryNorm ∞ (radial innerDisk r - HardySpec.star innerDisk) from by
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr using gap r hr)
  norm_num at bad

end FourVolumeAnalysis.AN04.Endpoint

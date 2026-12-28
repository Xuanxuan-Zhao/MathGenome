import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.C02_04
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.IntervalH1

noncomputable section
namespace FourVolumeAnalysis.AN17.C02_04
open MeasureTheory IntervalH1 Set Filter

private lemma first (m : ℝ) : deriv (profile m) = flux m := by
  funext t
  unfold profile flux
  convert (((hasDerivAt_id' t).sub ((hasDerivAt_pow 2 t).div_const 2)).const_mul (3*m)).deriv using 1
  ring

private lemma second (m : ℝ) : deriv (flux m) = fun _ => -(3*m) := by
  funext t
  unfold flux
  convert (((hasDerivAt_id' t).const_sub 1).const_mul (3*m)).deriv using 1
  ring

private lemma mean (m : ℝ) : (∫ t, profile m t ∂μ) = m := by
  let F := fun t : ℝ => 3*m*(t^2/2-t^3/6)
  have h (t : ℝ) : HasDerivAt F (profile m t) t := by
    unfold F profile
    convert ((((hasDerivAt_pow 2 t).div_const 2).sub
      ((hasDerivAt_pow 3 t).div_const 6)).const_mul (3*m)) using 1
    ring
  have hc : Continuous (profile m) := by unfold profile; fun_prop
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := 1) (fun t _ => h t) (hc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc] at H
  exact H.trans (by unfold F; ring)

private lemma cross {m : ℝ} {u v : Space} (hu : Represents u (profile m))
    (hv : feasible m v) : (∫ t, gradFn u t * gradFn v t ∂μ) = 3*m^2 := by
  obtain ⟨f,hf,h0,hm⟩ := hv
  have hc : ContDiff ℝ 1 (flux m) := by unfold flux; fun_prop
  have H := (hc.contDiffOn.absolutelyContinuousOnInterval).integral_mul_deriv_eq_deriv_mul hf.1
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    ← restrict_Ioo_eq_restrict_Ioc, second, h0, show flux m 1 = 0 by simp [flux],
    integral_const_mul, hm] at H
  refine Eq.trans (integral_congr_ae ?_) (H.trans (by ring))
  filter_upwards [hu.2.2.2,hf.2.2.2] with t ht ht'
  rw [ht,ht',first]

private lemma lp {u : Space} {f : ℝ → ℝ} (hu : Represents u f) :
    MemLp (gradFn u) 2 μ := hu.2.1.ae_eq hu.2.2.2.symm

private lemma trace_unique {u v : Space} {f g : ℝ → ℝ}
    (hu : Represents u f) (hv : Represents v g) (h0 : g 0 = f 0)
    (he : gradFn v =ᵐ[μ] gradFn u) : v = u := by
  have hd := hv.2.2.2.symm.trans (he.trans hu.2.2.2)
  have hg : g =ᵐ[μ] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hs : uIcc 0 t ⊆ uIcc (0:ℝ) 1 := by
      rw [uIcc_of_le zero_le_one]
      exact uIcc_subset_Icc (by simp) (Ioo_subset_Icc_self ht)
    have hi : (∫ x in (0:ℝ)..t, deriv g x) = ∫ x in (0:ℝ)..t, deriv f x := by
      apply intervalIntegral.integral_congr_ae_restrict
      have hm : volume.restrict (uIoc 0 t) ≤ μ := by
        unfold μ
        rw [restrict_Ioo_eq_restrict_Icc, ← uIcc_of_le (zero_le_one : (0:ℝ) ≤ 1)]
        exact Measure.restrict_mono (uIoc_subset_uIcc.trans hs) le_rfl
      exact hd.filter_mono (ae_mono hm)
    rw [(hv.1.mono hs).integral_deriv_eq_sub, (hu.1.mono hs).integral_deriv_eq_sub, h0] at hi
    linarith only [hi]
  have hv' : Represents v f := ⟨hu.1,hu.2.1,hv.2.2.1.trans hg,he.trans hu.2.2.2⟩
  exact (identification.2.1 f hu.1 hu.2.1).unique hv' hu

theorem minimum : minimumSpec := by
  intro m
  refine ⟨first m, by simp [flux], fun t => by simp [second], ?_⟩
  have hc : ContDiff ℝ 1 (profile m) := by unfold profile; fun_prop
  have hd : MemLp (deriv (profile m)) 2 μ := by
    rw [first]
    have h : Continuous (flux m) := by unfold flux; fun_prop
    refine MemLp.of_bound h.aestronglyMeasurable |3*m| ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs, flux, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2.le)]
    exact mul_le_of_le_one_right (abs_nonneg _) (sub_le_self _ ht.1.le)
  obtain ⟨u,hu,_⟩ := identification.2.1 _ hc.contDiffOn.absolutelyContinuousOnInterval hd
  have hu0 : profile m 0 = 0 := by simp [profile]
  have hf : feasible m u := ⟨_,hu,hu0,mean m⟩
  have hs : (∫ t, gradFn u t ^ 2 ∂μ) = 3*m^2 := by
    simpa only [sq] using cross hu hf
  refine ⟨u,hu,hf,by rw [energy,hs],?_⟩
  intro v hv
  have hcross := cross hu hv
  obtain ⟨g,hg,hg0,_⟩ := hv
  have hu2 := lp hu
  have hv2 := lp hg
  have hmul : Integrable (fun t => gradFn u t * gradFn v t) μ := hu2.integrable_mul hv2
  have hex : energy v - energy u = (∫ t, (gradFn v t - gradFn u t)^2 ∂μ) / 2 := by
    have e : (fun t => (gradFn v t - gradFn u t)^2) =
        fun t => (gradFn v t)^2 + (gradFn u t)^2 - 2 * (gradFn u t * gradFn v t) := by
      funext t
      ring
    unfold energy
    have hsum : Integrable (fun t => gradFn v t ^ 2 + gradFn u t ^ 2) μ :=
      hv2.integrable_sq.add hu2.integrable_sq
    rw [e, integral_sub hsum (hmul.const_mul 2),
      integral_add hv2.integrable_sq hu2.integrable_sq, integral_const_mul, hcross, hs]
    ring
  have hn : 0 ≤ (fun t => (gradFn v t - gradFn u t)^2) := fun t => sq_nonneg _
  refine ⟨hex, sub_nonneg.mp (hex.symm ▸ div_nonneg (integral_nonneg hn) (by norm_num)), ?_⟩
  refine ⟨fun he => trace_unique hu hg (hg0.trans hu0.symm) ?_, fun h => h ▸ rfl⟩
  have hz : (∫ t, (gradFn v t - gradFn u t)^2 ∂μ) = 0 := by linarith
  have ha := (integral_eq_zero_iff_of_nonneg hn (hv2.sub hu2).integrable_sq).mp hz
  filter_upwards [ha] with t ht
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ht)

end FourVolumeAnalysis.AN17.C02_04

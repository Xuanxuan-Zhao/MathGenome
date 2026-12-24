import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiRadialMean
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiLogArea
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiRadialWeight
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch13.MeanValueStrongPrinciple
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology Real

namespace YeChenII

open DiskSpec (HolomorphicOn UnivalentOn unitDisk)

private theorem unit_domain : DiskSpec.IsDomain unitDisk :=
  ⟨⟨0, mem_ball_self zero_lt_one⟩, isOpen_ball, (convex_ball (0 : ℂ) 1).isPreconnected⟩

private theorem norm_radial (t θ : ℝ) : ‖HiRadialWeightSpec.radialPoint t θ‖ = |t| := by
  simp [HiRadialWeightSpec.radialPoint, Complex.norm_exp]

private theorem radial_mem {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (θ : ℝ) :
    HiRadialWeightSpec.radialPoint t θ ∈ unitDisk := by
  change HiRadialWeightSpec.radialPoint t θ ∈ ball 0 1
  rw [mem_ball_zero_iff, norm_radial, abs_of_pos ht.1]
  exact ht.2

private theorem continuous_radialAngle (t : ℝ) : Continuous (HiRadialWeightSpec.radialPoint t) := by
  unfold HiRadialWeightSpec.radialPoint
  fun_prop

private theorem circle_integrable {L : ℂ → ℂ} (hL : HolomorphicOn unitDisk L)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn (fun θ => L (HiRadialWeightSpec.radialPoint t θ)) (Ioc 0 (2 * π)) := by
  have hc : Continuous (fun θ => L (HiRadialWeightSpec.radialPoint t θ)) :=
    continuous_iff_continuousAt.mpr (fun θ =>
      (hL.2 _ (radial_mem ht θ)).continuousAt.comp (continuous_radialAngle t).continuousAt)
  exact (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

theorem univalentDisk_omits_point : HiRadialMeanSpec.univalentDisk_omits_point_type := by
  intro g hg
  by_contra! h
  obtain ⟨k, hk, hd⟩ :=
    D12Complex.UnivalentHolomorphicInverse.injective_holomorphic_inverse _ _ unit_domain hg.1 hg.2
  have hd' : Differentiable ℂ k := fun z => (hd z (h z)).1.differentiableAt
  have hb : Bornology.IsBounded (range k) := by
    apply isBounded_ball.subset
    rintro _ ⟨z, rfl⟩
    exact hk.2.2.2.1 (h z)
  obtain ⟨c, hc⟩ := hd'.exists_eq_const_of_bounded hb
  have h0 : (0 : ℂ) ∈ unitDisk := mem_ball_self zero_lt_one
  have hh : (1 / 2 : ℂ) ∈ unitDisk := by
    change (1 / 2 : ℂ) ∈ ball 0 1
    rw [mem_ball_zero_iff, norm_div]
    norm_num
  have heq : (0 : ℂ) = 1 / 2 := calc
    0 = k (g 0) := (hk.2.2.2.2.1 h0).symm
    _ = k (g (1 / 2)) := by rw [hc]; rfl
    _ = 1 / 2 := hk.2.2.2.2.1 hh
  norm_num at heq

private theorem radialDerivative (L : ℂ → ℂ) (hL : HolomorphicOn unitDisk L)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (θ : ℝ) :
    HasDerivAt (fun r => L (HiRadialWeightSpec.radialPoint r θ))
      (deriv L (HiRadialWeightSpec.radialPoint t θ) * Complex.exp ((θ : ℂ) * Complex.I)) t := by
  let e := Complex.exp ((θ : ℂ) * Complex.I)
  have he : HasDerivAt (fun z : ℂ => z * e) e (t : ℂ) := by
    simpa using (hasDerivAt_id (t : ℂ)).mul_const e
  exact ((hL.2 _ (radial_mem ht θ)).hasDerivAt.comp (t : ℂ) he).comp_ofReal

private theorem tailFactor_tendsto (c : ℝ) :
    Tendsto (fun t : ℝ => (1 - t) ^ (1 / 4 : ℝ) * c) (𝓝[<] 1) (𝓝 0) := by
  have hc : Continuous (fun t : ℝ => (1 - t) ^ (1 / 4 : ℝ) * c) := by
    exact ((continuous_const.sub continuous_id).rpow_const (fun _ => Or.inr (by norm_num))).mul
      continuous_const
  have ht := hc.continuousAt.continuousWithinAt (x := (1 : ℝ)) (s := Iio 1)
  simpa using ht.tendsto

private abbrev angles : Set ℝ := Ioc 0 (2 * π)

theorem logBranchRadialLimit : HiRadialMeanSpec.logBranchRadialLimit_type := by
  classical
  intro g L y hg hy hL hexp
  let H : ℂ → ℝ := fun z => ‖deriv L z‖
  let D : ℂ → ℂ := unitDisk.indicator (deriv L)
  let P := HiRadialWeightSpec.radialWeightProfile H
  have hd : DifferentiableOn ℂ L unitDisk := fun z hz => (hL.2 z hz).differentiableWithinAt
  have hcD : ContinuousOn (deriv L) unitDisk := (hd.deriv hL.1).continuousOn
  have hmD : Measurable D := hcD.measurable_piecewise continuousOn_const hL.1.measurableSet
  have hmH : Measurable (unitDisk.indicator H) := hcD.norm.measurable_piecewise
    continuousOn_const hL.1.measurableSet
  have hE : HiRadialWeightSpec.weightedDiskEnergy H < ⊤ :=
    (logBranchEnergy g L y hg hy hL hexp).2
  obtain ⟨hP2, htail⟩ := radialWeightBound H hmH (fun _ _ => norm_nonneg _) hE
  have hP2' : IntegrableOn (fun θ => P θ ^ 2) angles := by simpa using (hP2 0).1
  have hP_nonneg (θ : ℝ) : 0 ≤ P θ := Real.sqrt_nonneg _
  have hP : IntegrableOn P angles := by
    have heq : P = fun θ => √(P θ ^ 2) := by
      funext θ
      rw [Real.sqrt_sq (hP_nonneg θ)]
    have hm : AEStronglyMeasurable P (volume.restrict angles) :=
      heq.symm ▸ (Real.continuous_sqrt.measurable.comp_aemeasurable
        hP2'.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    apply (hP2'.add (integrable_const 1)).mono' hm
    exact Eventually.of_forall fun θ => by
      rw [Real.norm_of_nonneg (hP_nonneg θ)]
      change P θ ≤ P θ ^ 2 + 1
      nlinarith [sq_nonneg (P θ - 1)]
  let F : ℝ → ℝ → ℂ := fun θ r => D (HiRadialWeightSpec.radialPoint r θ) * Complex.exp ((θ : ℂ) * Complex.I)
  -- Integrate the radial derivative from the fixed interior radius up to the endpoint.
  let Lstar : ℝ → ℂ := fun θ =>
    L (HiRadialWeightSpec.radialPoint (1 / 2) θ) + ∫ r in Ioc (1 / 2 : ℝ) 1, F θ r
  have hF : Measurable (fun p : ℝ × ℝ => F p.1 p.2) := by
    dsimp only [F]
    have hrad : Continuous (fun p : ℝ × ℝ => HiRadialWeightSpec.radialPoint p.2 p.1) := by
      unfold HiRadialWeightSpec.radialPoint
      fun_prop
    exact (hmD.comp hrad.measurable).mul (by fun_prop)
  have hmstar : AEStronglyMeasurable Lstar (volume.restrict angles) := by
    have hi := circle_integrable hL (show (1 / 2 : ℝ) ∈ Ioo 0 1 by constructor <;> norm_num)
    apply hi.aestronglyMeasurable.add
    exact hF.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  -- The fundamental theorem of calculus leaves only the derivative tail.
  have hmajor : ∀ᵐ θ : ℝ ∂volume, ∀ t ∈ Ico (1 / 2 : ℝ) 1,
      ‖L (HiRadialWeightSpec.radialPoint t θ) - Lstar θ‖ ≤ √(2 : ℝ) * (1 - t) ^ (1 / 4 : ℝ) * P θ := by
    filter_upwards [htail] with θ hθ
    have hFn {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
        ‖F θ r‖ = H (HiRadialWeightSpec.radialPoint r θ) := by
      simp [F, D, indicator_of_mem (radial_mem hr θ), H, Complex.norm_exp]
    have hFi (t : ℝ) (ht : t ∈ Ico (1 / 2 : ℝ) 1) : IntervalIntegrable (F θ) volume t 1 := by
      apply (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.2.le).mpr
      apply (hθ t ht).1.mono' (hF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      exact (hFn ⟨by linarith [ht.1, hr.1], hr.2⟩).le
    intro t ht
    have hbase : IntervalIntegrable (F θ) volume (1 / 2) 1 :=
      hFi _ ⟨le_rfl, by norm_num⟩
    have hu : ∀ r ∈ uIcc (1 / 2 : ℝ) t, r ∈ Ioo (0 : ℝ) 1 := by
      rw [uIcc_of_le ht.1]
      exact fun r hr => ⟨by linarith [hr.1], hr.2.trans_lt ht.2⟩
    have hsub : IntervalIntegrable (F θ) volume (1 / 2) t :=
      hbase.mono_set (by
        rw [uIcc_of_le ht.1, uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
        exact Icc_subset_Icc_right ht.2.le)
    have hFTC : (∫ r in (1 / 2 : ℝ)..t, F θ r) =
        L (HiRadialWeightSpec.radialPoint t θ) - L (HiRadialWeightSpec.radialPoint (1 / 2) θ) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hsub
      intro r hr
      simpa only [F, D, indicator_of_mem (radial_mem (hu r hr) θ)] using
        radialDerivative L hL (hu r hr) θ
    have hdiff : L (HiRadialWeightSpec.radialPoint t θ) - Lstar θ = -(∫ r in t..1, F θ r) := by
      have ha := intervalIntegral.integral_add_adjacent_intervals hsub (hFi t ht)
      rw [hFTC, intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at ha
      dsimp [Lstar]
      linear_combination ha
    rw [hdiff, norm_neg]
    refine (intervalIntegral.norm_integral_le_integral_norm ht.2.le).trans ?_
    rw [intervalIntegral.integral_of_le ht.2.le, integral_Ioc_eq_integral_Ioo]
    exact (setIntegral_congr_fun measurableSet_Ioo (fun r hr =>
      hFn ⟨by linarith [ht.1, hr.1], hr.2⟩)).trans_le (hθ t ht).2
  have hmajorA := ae_restrict_of_ae hmajor (s := angles)
  have hstar : IntegrableOn Lstar angles := by
    have hi := circle_integrable hL (show (1 / 2 : ℝ) ∈ Ioo 0 1 by constructor <;> norm_num)
    let C : ℝ := √(2 : ℝ) * (1 - 1 / 2) ^ (1 / 4 : ℝ)
    apply (hi.norm.add (hP.const_mul C)).mono' hmstar
    filter_upwards [hmajorA] with θ hθ
    exact (norm_le_norm_add_norm_sub (L (HiRadialWeightSpec.radialPoint (1 / 2) θ)) (Lstar θ)).trans
      (add_le_add le_rfl (hθ (1 / 2) ⟨le_rfl, by norm_num⟩))
  refine ⟨Lstar, ?_, hstar, fun t ht => ((circle_integrable hL ht).sub hstar).norm, ?_⟩
  · filter_upwards [hmajor] with θ hθ
    rw [tendsto_iff_dist_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ (tailFactor_tendsto (√(2 : ℝ) * P θ))
    filter_upwards [Ico_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with t ht
    simpa only [dist_eq_norm, mul_comm, mul_left_comm, mul_assoc] using hθ t ht
  · apply squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _)
      _ (tailFactor_tendsto (√(2 : ℝ) * ∫ θ in angles, P θ))
    filter_upwards [Ico_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with t ht
    have hm := integral_mono_of_nonneg (Eventually.of_forall fun θ => norm_nonneg
      (L (HiRadialWeightSpec.radialPoint t θ) - Lstar θ))
      (hP.const_mul (√(2 : ℝ) * (1 - t) ^ (1 / 4 : ℝ)))
      (hmajorA.mono fun θ hθ => hθ t ht)
    change (∫ θ in angles, ‖L (HiRadialWeightSpec.radialPoint t θ) - Lstar θ‖) ≤ _
    simpa only [integral_const_mul, mul_comm, mul_left_comm, mul_assoc] using hm


private theorem radialLimit_frontier {g : ℂ → ℂ} (hg : UnivalentOn unitDisk g)
    {θ : ℝ} {w : ℂ} (hw : Tendsto (fun t => g (HiRadialWeightSpec.radialPoint t θ)) (𝓝[<] 1) (𝓝 w)) :
    w ∈ frontier (g '' unitDisk) := by
  have he : ∀ᶠ t in 𝓝[<] (1 : ℝ), HiRadialWeightSpec.radialPoint t θ ∈ unitDisk :=
    Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) (fun _ ht => radial_mem ht θ)
  refine ⟨mem_closure_of_tendsto hw (he.mono fun _ ht => mem_image_of_mem _ ht), ?_⟩
  intro h
  have hin : w ∈ g '' unitDisk := interior_subset h
  obtain ⟨k, hk, _⟩ :=
    D12Complex.UnivalentHolomorphicInverse.injective_holomorphic_inverse _ _ unit_domain hg.1 hg.2
  have hkg : Tendsto (fun t => k (g (HiRadialWeightSpec.radialPoint t θ))) (𝓝[<] 1) (𝓝 (k w)) :=
    (hk.2.1.2 w hin).continuousAt.tendsto.comp hw
  have hrad : Continuous (fun t : ℝ => HiRadialWeightSpec.radialPoint t θ) := by
    unfold HiRadialWeightSpec.radialPoint
    fun_prop
  have hkval : k w = HiRadialWeightSpec.radialPoint 1 θ :=
    tendsto_nhds_unique_of_eventuallyEq hkg hrad.continuousAt.continuousWithinAt
      (he.mono fun _ ht => hk.2.2.2.2.1 ht)
  have hkn : ‖k w‖ < 1 := mem_ball_zero_iff.mp (hk.2.2.2.1 hin)
  rw [hkval, norm_radial, abs_one] at hkn
  exact lt_irrefl _ hkn

private theorem radialLimit_exp {g L : ℂ → ℂ} {y : ℂ}
    (hexp : ∀ z ∈ unitDisk, Complex.exp (L z) = g z - y)
    {Lstar : ℝ → ℂ} {θ : ℝ}
    (hθ : Tendsto (fun t => L (HiRadialWeightSpec.radialPoint t θ)) (𝓝[<] 1) (𝓝 (Lstar θ))) :
    Tendsto (fun t => g (HiRadialWeightSpec.radialPoint t θ)) (𝓝[<] 1) (𝓝 (Complex.exp (Lstar θ) + y)) := by
  apply ((Complex.continuous_exp.continuousAt.tendsto.comp hθ).add_const y).congr'
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  rw [Function.comp_apply, hexp _ (radial_mem ht θ), sub_add_cancel]

private theorem logBoundaryMean {L : ℂ → ℂ} (hL : HolomorphicOn unitDisk L)
    {Lstar : ℝ → ℂ} (hi : IntegrableOn Lstar angles)
    (hlim : Tendsto (fun t => ∫ θ in angles, ‖L (HiRadialWeightSpec.radialPoint t θ) - Lstar θ‖)
      (𝓝[<] 1) (𝓝 0)) :
    (2 * π)⁻¹ * (∫ θ in angles, (Lstar θ).re) = (L 0).re := by
  let m : ℝ → ℝ := fun t => ∫ θ in angles, (L (HiRadialWeightSpec.radialPoint t θ)).re
  let mstar : ℝ := ∫ θ in angles, (Lstar θ).re
  have hm : Tendsto m (𝓝[<] 1) (𝓝 mstar) := by
    rw [tendsto_iff_dist_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ hlim
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
    have hri : IntegrableOn (fun θ => (L (HiRadialWeightSpec.radialPoint t θ)).re) angles :=
      Complex.reCLM.integrable_comp (circle_integrable hL ht)
    have hrs : IntegrableOn (fun θ => (Lstar θ).re) angles := Complex.reCLM.integrable_comp hi
    have habs : ∀ θ : ℝ, ‖(L (HiRadialWeightSpec.radialPoint t θ)).re - (Lstar θ).re‖ ≤
        ‖L (HiRadialWeightSpec.radialPoint t θ) - Lstar θ‖ := fun θ => by
      simpa only [Real.norm_eq_abs, Complex.sub_re] using Complex.abs_re_le_norm (L (HiRadialWeightSpec.radialPoint t θ) - Lstar θ)
    change dist (∫ θ in angles, (L (HiRadialWeightSpec.radialPoint t θ)).re) _ ≤ _
    rw [dist_eq_norm, show mstar = ∫ θ in angles, (Lstar θ).re from rfl, ← integral_sub hri hrs]
    exact (norm_integral_le_integral_norm _).trans
      (integral_mono (hri.sub hrs).norm ((circle_integrable hL ht).sub hi).norm habs)
  have hmean : ∀ᶠ t in 𝓝[<] (1 : ℝ), (2 * π)⁻¹ * m t = (L 0).re := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
    have hs : closedBall (0 : ℂ) t ⊆ unitDisk := closedBall_subset_ball ht.2
    have h := D12Complex.MeanValueStrongPrinciple.circle_mean_value _ _
      (D12Complex.HarmonicFoundation.holomorphic_harmonic_re _ _ hL) 0 t ht.1 hs
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le] at h
    simpa only [m, angles, zero_add, HiRadialWeightSpec.radialPoint] using h.symm
  exact tendsto_nhds_unique_of_eventuallyEq (hm.const_mul _) tendsto_const_nhds hmean

theorem univalentRadialMean : HiRadialMeanSpec.univalentRadialMean_type := by
  intro g hg
  obtain ⟨y₀, hy₀⟩ := univalentDisk_omits_point g hg
  obtain ⟨L₀, hL₀, he₀⟩ := existsLogBranch g y₀ hg hy₀
  obtain ⟨L₀star, h₀, _⟩ := logBranchRadialLimit g L₀ y₀ hg hy₀ hL₀.1 he₀
  let gstar : ℝ → ℂ := fun θ => Complex.exp (L₀star θ) + y₀
  have harg : ∀ᵐ θ : ℝ ∂volume,
      Tendsto (fun t => g (HiRadialWeightSpec.radialPoint t θ)) (𝓝[<] 1) (𝓝 (gstar θ)) :=
    h₀.mono fun _ hθ => radialLimit_exp he₀ hθ
  refine ⟨gstar, harg.mono (fun _ hθ => ⟨radialLimit_frontier hg hθ, hθ⟩), ?_⟩
  intro y hy
  obtain ⟨L, hL, he⟩ := existsLogBranch g y hg hy
  obtain ⟨Lstar, hrad, hi, _, hlim⟩ := logBranchRadialLimit g L y hg hy hL.1 he
  have hvalue : ∀ᵐ θ : ℝ ∂volume, gstar θ - y = Complex.exp (Lstar θ) := by
    filter_upwards [harg, hrad] with θ hgθ hLθ
    rw [tendsto_nhds_unique hgθ (radialLimit_exp he hLθ), add_sub_cancel_right]
  have hne : ∀ᵐ θ : ℝ ∂volume, gstar θ ≠ y :=
    hvalue.mono fun θ hθ h => Complex.exp_ne_zero _ (hθ.symm.trans (sub_eq_zero.mpr h))
  have heq : (fun θ => (Lstar θ).re) =ᵐ[volume.restrict angles]
      fun θ => Real.log ‖gstar θ - y‖ := by
    apply ae_restrict_of_ae
    filter_upwards [hvalue] with θ hθ
    rw [hθ, Complex.norm_exp, Real.log_exp]
  refine ⟨hne, (Complex.reCLM.integrable_comp hi).congr heq, ?_⟩
  rw [← integral_congr_ae heq, logBoundaryMean hL.1 hi hlim,
    ← he 0 (mem_ball_self zero_lt_one), Complex.norm_exp, Real.log_exp]

end YeChenII

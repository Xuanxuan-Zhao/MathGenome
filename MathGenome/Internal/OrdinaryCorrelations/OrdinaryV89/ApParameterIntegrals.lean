import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApParameterIntegrals
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApContour
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApFubini
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp

open Complex Filter Function MeasureTheory Metric Set
open scoped ENNReal Interval NNReal

namespace OrdinaryV89.ApParameterIntegrals

private theorem exchangeOfSigmaFinite {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SigmaFinite μ] {f : ℂ → X → ℂ}
    {a : ℂ} {r : ℝ} (hr : 0 < r) {k : ℂ → ℂ}
    (hk : ContinuousOn k (sphere a r))
    (hc : ∀ x, ContinuousOn (fun w ↦ f w x) (sphere a r))
    (hm : ∀ w ∈ sphere a r, Measurable (f w))
    {M : X → ℝ} (hM : Integrable M μ)
    (hb : ∀ᵐ x ∂μ, ∀ w ∈ sphere a r, ‖f w x‖ ≤ M x) :
    CircleIntegrable (fun w ↦ k w * ∫ x, f w x ∂μ) a r ∧
    Integrable (fun x ↦ ∮ w in C(a, r), k w * f w x) μ ∧
    (∮ w in C(a, r), k w * ∫ x, f w x ∂μ) =
      ∫ x, (∮ w in C(a, r), k w * f w x) ∂μ := by
  let ν : Measure ℝ := volume.restrict (Ioc 0 (2 * Real.pi))
  let d : ℝ → ℂ := fun θ ↦ deriv (circleMap a r) θ
  let g : X × ℝ → ℂ := fun p ↦ d p.2 * (k (circleMap a r p.2) * f (circleMap a r p.2) p.1)
  have hmem (θ : ℝ) : circleMap a r θ ∈ sphere a r := circleMap_mem_sphere a hr.le θ
  have hmeas : Measurable g := by
    have hd : Continuous d := by
      dsimp [d]
      simp only [deriv_circleMap]
      fun_prop
    have hkc : Continuous (k ∘ circleMap a r) :=
      hk.comp_continuous (continuous_circleMap a r) hmem
    have hf' : Measurable (uncurry (fun θ : ℝ ↦ f (circleMap a r θ))) :=
      measurable_uncurry_of_continuous_of_measurable
        (fun x ↦ (hc x).comp_continuous (continuous_circleMap a r) hmem)
        (fun θ ↦ hm _ (hmem θ))
    exact (hd.measurable.comp measurable_snd).mul
      ((hkc.measurable.comp measurable_snd).mul (hf'.comp measurable_swap))
  obtain ⟨w₀, _, hmax⟩ := (isCompact_sphere a r).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr hr.le) hk.norm
  let C : ℝ := ‖k w₀‖
  have hdom : Integrable (fun p : X × ℝ ↦ (r * C) * ‖M p.1‖) (μ.prod ν) := by
    have hconst : Integrable (fun _ : ℝ ↦ (1 : ℝ)) ν := integrable_const _
    simpa using (hM.norm.const_mul (r * C)).mul_prod hconst
  have hg : Integrable g (μ.prod ν) := by
    apply hdom.mono' hmeas.aestronglyMeasurable
    have hprod :
        ∀ᵐ p ∂μ.prod ν, ∀ w ∈ sphere a r, ‖f w p.1‖ ≤ M p.1 :=
      Measure.quasiMeasurePreserving_fst.ae hb
    filter_upwards [hprod] with ⟨x, θ⟩ hx
    have hd : ‖d θ‖ = r := by
      simp [d, deriv_circleMap, abs_of_pos hr]
    change ‖d θ * (k (circleMap a r θ) * f (circleMap a r θ) x)‖ ≤ (r * C) * ‖M x‖
    rw [norm_mul, norm_mul, hd, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hr.le
    exact mul_le_mul (hmax (hmem θ)) ((hx _ (hmem θ)).trans (le_abs_self _))
      (norm_nonneg _) (norm_nonneg _)
  obtain ⟨_, _, hi, ho, hp, hq⟩ := ApFubini.fubini μ ν g hg
  have hleft (θ : ℝ) :
      (∫ x, g (x, θ) ∂μ) = d θ * (k (circleMap a r θ) * ∫ x, f (circleMap a r θ) x ∂μ) := by
    simp only [g, integral_const_mul]
  have hright (x : X) : (∫ θ, g (x, θ) ∂ν) = ∮ w in C(a, r), k w * f w x := by
    rw [circleIntegral, intervalIntegral.integral_of_le Real.two_pi_pos.le]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [circleIntegrable_iff, intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le]
    simpa only [IntegrableOn, hleft, smul_eq_mul, ν, d] using ho
  · simpa only [hright] using hi
  · rw [circleIntegral, intervalIntegral.integral_of_le Real.two_pi_pos.le]
    simpa only [smul_eq_mul, hleft, hright, ν, d] using hq.symm.trans hp

theorem circleIntegralCommutes : ApParameterIntegralsSpec.circleIntegralCommutes := by
  intro X mX μ U f _ hf hm hdom a r hr hball k hk
  obtain ⟨M, hM, hb⟩ := hdom (closedBall a r) (isCompact_closedBall a r) hball
  have hc (x : X) : ContinuousOn (fun w ↦ f w x) (sphere a r) :=
    (hf x).continuousOn.mono (sphere_subset_closedBall.trans hball)
  have hm' (w : ℂ) (hw : w ∈ sphere a r) : Measurable (f w) :=
    hm w (hball (sphere_subset_closedBall hw))
  have hb' : ∀ᵐ x ∂μ, ∀ w ∈ sphere a r, ‖f w x‖ ≤ M x :=
    hb.mono fun _ hx w hw ↦ hx w (sphere_subset_closedBall hw)
  -- Both integrals can be restricted to a σ-finite support of the majorant.
  obtain ⟨s, hs, hzero, hσ⟩ := hM.aefinStronglyMeasurable.exists_set_sigmaFinite
  let _ := hσ
  have hvanish : ∀ᵐ x ∂μ, x ∉ s → ∀ w ∈ sphere a r, f w x = 0 := by
    apply (ae_restrict_iff' (μ := μ) hs.compl).mp
    filter_upwards [hzero, ae_restrict_of_ae hb'] with x hx hbound w hw
    exact norm_le_zero_iff.mp ((hbound w hw).trans_eq hx)
  have houter : EqOn (fun w ↦ k w * ∫ x in s, f w x ∂μ)
      (fun w ↦ k w * ∫ x, f w x ∂μ) (sphere a r) := by
    intro w hw
    exact congrArg (k w * ·)
      (setIntegral_eq_integral_of_ae_compl_eq_zero (hvanish.mono fun _ hx hxs ↦ hx hxs w hw))
  let J : X → ℂ := fun x ↦ ∮ w in C(a, r), k w * f w x
  have hJ : ∀ᵐ x ∂μ, x ∉ s → J x = 0 := by
    filter_upwards [hvanish] with x hx hxs
    calc
      J x = ∮ w in C(a, r), (0 : ℂ) :=
        circleIntegral.integral_congr hr.le fun w hw ↦ by rw [hx hxs w hw, mul_zero]
      _ = 0 := by simp [circleIntegral]
  obtain ⟨hc', hi, heq⟩ := exchangeOfSigmaFinite (μ := μ.restrict s) hr hk hc hm' hM.integrableOn
    (ae_restrict_of_ae hb')
  refine ⟨(circleIntegrable_congr (by simpa [abs_of_pos hr] using houter)).mp hc',
    IntegrableOn.integrable_of_ae_notMem_eq_zero (s := s) hi hJ, ?_⟩
  calc
    _ = ∮ w in C(a, r), k w * ∫ x in s, f w x ∂μ :=
      circleIntegral.integral_congr hr.le houter.symm
    _ = _ := heq.trans (setIntegral_eq_integral_of_ae_compl_eq_zero hJ)

private theorem exists_closedDisk {U : Set ℂ} (hU : IsOpen U) {a : ℂ} (ha : a ∈ U) :
    ∃ r > 0, closedBall a r ⊆ U := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU a ha
  exact ⟨ε / 2, by positivity, (closedBall_subset_ball (by linarith)).trans hball⟩

theorem holomorphicIntegral : ApParameterIntegralsSpec.holomorphicIntegral := by
  intro X mX μ U f hU hf hm hdom
  refine ⟨?_, ?_⟩
  · intro a ha
    obtain ⟨M, hi, hb⟩ := hdom {a} (isCompact_singleton) (singleton_subset_iff.mpr ha)
    exact hi.mono' (hm a ha).aestronglyMeasurable (hb.mono fun _ hx ↦ hx a (mem_singleton a))
  · intro a ha
    obtain ⟨r, hr, hball⟩ := exists_closedDisk hU ha
    let R : ℝ≥0 := ⟨r, hr.le⟩
    let G : ℂ → ℂ := fun w ↦ ∫ x, f w x ∂μ
    have hG : CircleIntegrable G a r := by
      simpa [G] using (circleIntegralCommutes hU hf hm hdom hr hball
        (k := fun _ ↦ 1) continuousOn_const).1
    have hp := hasFPowerSeriesOn_cauchy_integral (R := R) hG (show 0 < R from hr)
    have heq : EqOn (fun z ↦ (2 * (Real.pi : ℂ) * I)⁻¹ •
        (∮ w in C(a, r), (w - z)⁻¹ • G w)) G (eball a (R : ℝ≥0∞)) := by
      intro z hz
      have hz' : z ∈ ball a r := by
        change z ∈ ball a (R : ℝ)
        rwa [← Metric.eball_coe]
      let k : ℂ → ℂ := fun w ↦ (w - z)⁻¹
      have hk : ContinuousOn k (sphere a r) := by
        apply (continuousOn_id.sub continuousOn_const).inv₀
        intro w hw
        change w - z ≠ 0
        intro he
        have h := sub_eq_zero.mp he
        subst w
        exact (ne_of_lt (mem_ball.mp hz')) (mem_sphere.mp hw)
      have hswap := (circleIntegralCommutes hU hf hm hdom hr hball hk).2.2
      have hc (x : X) := ApContour.cauchyIntegralFormula (f := fun w ↦ f w x)
        hU (hf x) hr hball hz'
      change (2 * (Real.pi : ℂ) * I)⁻¹ •
        (∮ w in C(a, r), (w - z)⁻¹ • G w) = G z
      simp only [smul_eq_mul]
      rw [show (fun w ↦ (w - z)⁻¹ * G w) = (fun w ↦ k w * ∫ x, f w x ∂μ) from rfl,
        hswap, ← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun x ↦ by
        simpa only [k, div_eq_inv_mul] using (hc x).symm
    exact (hp.congr heq).hasFPowerSeriesAt.differentiableAt.differentiableWithinAt

theorem iteratedDerivIntegral : ApParameterIntegralsSpec.iteratedDerivIntegral := by
  intro X mX μ U f hU hf hm hdom n z hz
  obtain ⟨r, hr, hball⟩ := exists_closedDisk hU hz
  let k : ℂ → ℂ := fun w ↦ 1 / (w - z) ^ (n + 1)
  have hk : ContinuousOn k (sphere z r) := by
    apply continuousOn_const.div ((continuousOn_id.sub continuousOn_const).pow _)
    intro w hw
    change (w - z) ^ (n + 1) ≠ 0
    apply pow_ne_zero
    intro he
    have hh := mem_sphere.mp hw
    rw [sub_eq_zero.mp he, dist_self] at hh
    exact hr.ne' hh.symm
  obtain ⟨_, hint, hswap⟩ := circleIntegralCommutes hU hf hm hdom hr hball hk
  let c : ℂ := 2 * (Real.pi : ℂ) * I / n.factorial
  have hc : c ≠ 0 := div_ne_zero two_pi_I_ne_zero (Nat.cast_ne_zero.mpr n.factorial_ne_zero)
  have hpoint (x : X) : (∮ w in C(z, r), k w * f w x) =
      c * iteratedDeriv n (fun w ↦ f w x) z :=
    (hf x).mono hball |>.circleIntegral_one_div_sub_center_pow_smul hr n
  have hG : (∮ w in C(z, r), k w * ∫ x, f w x ∂μ) =
      c * iteratedDeriv n (fun w ↦ ∫ x, f w x ∂μ) z :=
    ((holomorphicIntegral hU hf hm hdom).2.mono hball).circleIntegral_one_div_sub_center_pow_smul hr n
  refine ⟨?_, ?_⟩
  · have hi := hint.const_mul c⁻¹
    simpa only [hpoint, ← mul_assoc, inv_mul_cancel₀ hc, one_mul] using hi
  · apply mul_left_cancel₀ hc
    rw [← hG, hswap, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall hpoint)

end OrdinaryV89.ApParameterIntegrals

import MathGenome.Internal.HarmonicAnalysis01.AN06.SingularIntegrals.ConvolutionBounds
import MathGenome.Internal.HarmonicAnalysis01.AN06.SingularIntegrals.HomogeneousConvergence
import MathGenome.Internal.HarmonicAnalysis01.AN06.SingularIntegrals.WeakTruncation
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.SingularIntegrals.PrincipalValueEndpoint

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace AN06.SingularIntegrals

open AN06.Fourier (Euclidean)

/-- A single error bound, uniform in the positive radius, transfers both modes
of convergence from the approximants. -/
private theorem convergence_of_approximation {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (F : ℝ → X → ℂ) (v : X → ℂ) (G : ℕ → ℝ → X → ℂ) (w : ℕ → X → ℂ)
    (b : ℕ → X → ℝ)
    (hb : TendstoInMeasure μ b atTop 0)
    (hae : ∀ n, ∀ᵐ x ∂μ, Tendsto (fun ε => G n ε x) (𝓝[>] 0) (𝓝 (w n x)))
    (hmeasure : ∀ n, TendstoInMeasure μ (G n) (𝓝[>] 0) (w n))
    (hbound : ∀ n, ∀ᵐ x ∂μ, ∀ ε > 0, dist (F ε x) (v x) ≤ b n x + dist (G n ε x) (w n x)) :
    (∀ᵐ x ∂μ, Tendsto (fun ε => F ε x) (𝓝[>] 0) (𝓝 (v x))) ∧
      TendstoInMeasure μ F (𝓝[>] 0) v := by
  constructor
  · obtain ⟨a, _, ha⟩ := hb.exists_seq_tendsto_ae
    filter_upwards [ha, ae_all_iff.mpr hae, ae_all_iff.mpr hbound] with x hx hG hboundx
    rw [Metric.tendsto_nhds]
    intro t ht
    obtain ⟨n, hn⟩ := (hx.eventually (gt_mem_nhds (show (0 : ℝ) < t / 2 by positivity))).exists
    have h := Metric.tendsto_nhds.mp (hG (a n)) (t / 2) (by positivity)
    filter_upwards [h, self_mem_nhdsWithin] with ε hε hεpos
    exact (hboundx (a n) ε hεpos).trans_lt (by linarith)
  · rw [tendstoInMeasure_iff_dist]
    intro t ht
    rw [ENNReal.tendsto_nhds_zero]
    intro δ hδ
    have ht' : 0 < t / 2 := by positivity
    have hδ' : 0 < δ / 2 := ENNReal.div_pos hδ.ne' (by simp)
    have hsmall := (tendstoInMeasure_iff_norm.mp hb) (t / 2) ht'
    obtain ⟨n, hn⟩ := (ENNReal.tendsto_nhds_zero.mp hsmall (δ / 2) hδ').exists
    have hm := (tendstoInMeasure_iff_dist.mp (hmeasure n)) (t / 2) ht'
    filter_upwards [ENNReal.tendsto_nhds_zero.mp hm (δ / 2) hδ', self_mem_nhdsWithin]
      with ε hε hεpos
    calc
      μ {x | t ≤ dist (F ε x) (v x)} ≤
          μ ({x | t / 2 ≤ ‖b n x - (0 : X → ℝ) x‖} ∪
              {x | t / 2 ≤ dist (G n ε x) (w n x)}) := by
        apply measure_mono_ae
        filter_upwards [hbound n] with x hx hxt
        simp only [mem_union, mem_ofPred_eq, Pi.zero_apply, sub_zero, Real.norm_eq_abs]
        by_contra! h
        have hxb := hx ε hεpos
        change t ≤ dist (F ε x) (v x) at hxt
        linarith [le_abs_self (b n x)]
      _ ≤ μ {x | t / 2 ≤ ‖b n x - (0 : X → ℝ) x‖} +
          μ {x | t / 2 ≤ dist (G n ε x) (w n x)} := measure_union_le _ _
      _ ≤ δ / 2 + δ / 2 := add_le_add hn hε
      _ = δ := ENNReal.add_halves δ

private theorem ae_maximalTruncation_lt_top {d : ℕ} {K : Kernel d} {C : ℝ≥0}
    {f : Euclidean d → ℂ} (hf : MemLp f 1 volume)
    (hweak : ∀ t : ℝ, 0 < t → volume {x | ENNReal.ofReal t < maximalTruncation K f x} ≤
      (C : ℝ≥0∞) * eLpNorm f 1 volume / ENNReal.ofReal t) :
    ∀ᵐ x ∂volume, maximalTruncation K f x < ∞ := by
  rw [ae_iff]
  have hlim : Tendsto (fun t : ℝ => (C : ℝ≥0∞) * eLpNorm f 1 volume / ENNReal.ofReal t)
      atTop (𝓝 0) := by
    have hfinite : (C : ℝ≥0∞) * eLpNorm f 1 volume ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top hf.eLpNorm_ne_top
    simpa [hfinite] using ENNReal.Tendsto.const_div ENNReal.tendsto_ofReal_atTop (Or.inr hfinite)
  apply le_antisymm _ bot_le
  apply ge_of_tendsto hlim
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  refine (measure_mono ?_).trans (hweak t ht)
  intro x hx
  change ¬ maximalTruncation K f x < ∞ at hx
  exact ENNReal.ofReal_lt_top.trans_le (not_lt.mp hx)

private theorem radialTruncation_sub_one {d : ℕ} (hd : 0 < d)
    {K : Kernel d} {A : ℝ≥0} (hm : KernelMeasurable K) (hs : KernelSize K A)
    {f g : Euclidean d → ℂ} (hf : MemLp f 1 volume) (hg : MemLp g 1 volume)
    {ε : ℝ} (hε : 0 < ε) (x : Euclidean d) :
    radialTruncation K (f - g) ε x = radialTruncation K f ε x - radialTruncation K g ε x := by
  simp only [radialTruncation, Specs.AN06.SingularIntegrals.radialTruncation,
    Pi.sub_apply, mul_sub]
  exact integral_sub
    (radialTruncation_integrable hd hm hs le_rfl ENNReal.one_lt_top hf hε x)
    (radialTruncation_integrable hd hm hs le_rfl ENNReal.one_lt_top hg hε x)

private theorem maximal_error_tendstoInMeasure {d : ℕ} {K : Kernel d} {C : ℝ≥0}
    (u : ℕ → Euclidean d → ℂ)
    (hweak : ∀ (n : ℕ) (t : ℝ), 0 < t →
      volume {x | ENNReal.ofReal t < maximalTruncation K (u n) x} ≤
        (C : ℝ≥0∞) * eLpNorm (u n) 1 volume / ENNReal.ofReal t)
    (hu : Tendsto (fun n => eLpNorm (u n) 1 volume) atTop (𝓝 0)) :
    TendstoInMeasure volume (fun n x => (maximalTruncation K (u n) x).toReal) atTop 0 := by
  rw [tendstoInMeasure_iff_norm]
  intro t ht
  have ht' : 0 < t / 2 := by positivity
  have hlim : Tendsto (fun n => (C : ℝ≥0∞) * eLpNorm (u n) 1 volume /
      ENNReal.ofReal (t / 2)) atTop (𝓝 0) := by
    simpa [ht'.ne'] using
      ENNReal.Tendsto.div_const (b := ENNReal.ofReal (t / 2))
        (ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞)) hu (Or.inr ENNReal.coe_ne_top))
        (Or.inr (ENNReal.ofReal_pos.mpr ht').ne')
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le) ?_
  intro n
  refine (measure_mono ?_).trans (hweak n (t / 2) ht')
  intro x hx
  simp only [mem_ofPred_eq, Pi.zero_apply, sub_zero, Real.norm_of_nonneg ENNReal.toReal_nonneg] at hx
  change ENNReal.ofReal (t / 2) < maximalTruncation K (u n) x
  have h : t / 2 < (maximalTruncation K (u n) x).toReal := by linarith
  exact (ENNReal.ofReal_lt_ofReal_iff (ht.trans_le hx)).2 h |>.trans_le ENNReal.ofReal_toReal_le

private theorem endpoint_convergence {d : ℕ} (hd : 0 < d)
    (k : Euclidean d → ℂ) (T : Operator d) (hk : HomogeneousKernel k) (hT : SmoothL2Action T k)
    (S : Extension d) (hS : Compatible T S) {Cweak : ℝ≥0} (hw : WeakBound S Cweak)
    {A Cmax : ℝ≥0} (hK : StandardKernel T (convolutionKernel k) 1 A)
    (hm : ∀ (f : Euclidean d → ℂ), MemLp f 1 volume → ∀ (t : ℝ), 0 < t →
      volume {x | ENNReal.ofReal t < maximalTruncation (convolutionKernel k) f x} ≤
        (Cmax : ℝ≥0∞) * eLpNorm f 1 volume / ENNReal.ofReal t)
    (f : Euclidean d → ℂ) (hf : MemLp f 1 volume) :
    (∀ᵐ x ∂volume, Tendsto (fun ε => radialTruncation (convolutionKernel k) f ε x)
      (𝓝[>] 0) (𝓝 (S (hf.toLp f) x))) ∧
    TendstoInMeasure volume (radialTruncation (convolutionKernel k) f) (𝓝[>] 0)
      (S (hf.toLp f) : Euclidean d → ℂ) := by
  obtain ⟨u, hu⟩ := ExpandedFA.SingularIntegrals.CZWeak.core_dense_sequence (hf.toLp f)
  let g : ℕ → Euclidean d → ℂ := fun n => (u n).val
  have hg (n : ℕ) : MemLp (g n) 1 volume := Lp.memLp (u n).val
  have hg₂ (n : ℕ) : MemLp (g n) 2 volume := (u n).property
  let v : Euclidean d → ℂ := S (hf.toLp f)
  let w : ℕ → Euclidean d → ℂ := fun n => S (u n).val
  have hc (n : ℕ) : w n =ᵐ[volume] (T ((hg₂ n).toLp (g n)) : Euclidean d → ℂ) := by
    simpa only [w, g, Lp.toLp_coeFn] using (compatible_iff_ae T S).1 hS (g n) (hg n) (hg₂ n)
  -- At exponent two the strong action is the original operator.
  let p₂ : Exponent := ⟨2, ENNReal.one_lt_two, ENNReal.ofNat_lt_top⟩
  have hT₂ : Agrees T p₂ T := fun g h₁ h₂ => by rfl
  have hcore (n : ℕ) := homogeneous_convergence hd k T hk hT p₂ T hT₂ (g n) (hg₂ n)
  have hae (n : ℕ) : ∀ᵐ x ∂volume,
      Tendsto (fun ε => radialTruncation (convolutionKernel k) (g n) ε x) (𝓝[>] 0) (𝓝 (w n x)) := by
    filter_upwards [(hcore n).2.1, hc n] with x hx he
    rwa [he]
  have hmeasure (n : ℕ) :
      TendstoInMeasure volume (radialTruncation (convolutionKernel k) (g n)) (𝓝[>] 0) (w n) :=
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (hfg := (hcore n).2.2)).congr_right (hc n).symm
  -- The two weak estimates control the two approximation errors in measure.
  let m : ℕ → Euclidean d → ℝ := fun n x =>
    (maximalTruncation (convolutionKernel k) (f - g n) x).toReal
  have hgLim : Tendsto (fun n => (hg n).toLp (g n)) atTop (𝓝 (hf.toLp f)) := by
    simpa only [g, Lp.toLp_coeFn] using hu
  have hdiff : Tendsto (fun n => eLpNorm (f - g n) 1 volume) atTop (𝓝 0) := by
    simp_rw [eLpNorm_sub_comm f]
    exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' g hg f hf).mp hgLim
  have hmLim : TendstoInMeasure volume m atTop 0 :=
    maximal_error_tendstoInMeasure (fun n => f - g n)
      (fun n => hm _ (hf.sub (hg n))) hdiff
  have hwLim : TendstoInMeasure volume w atTop v :=
    P102.U2.CZWeakExtension.MeasureTools.continuous_in_measure S _ hw _ _ hu
  have herr : TendstoInMeasure volume (fun n x => ‖w n x - v x‖) atTop 0 := by
    rw [tendstoInMeasure_iff_norm] at hwLim ⊢
    simpa only [Pi.zero_apply, sub_zero, Real.norm_of_nonneg (norm_nonneg _)] using hwLim
  have hb : TendstoInMeasure volume (fun n x => m n x + ‖w n x - v x‖) atTop 0 := by
    change TendstoInMeasure volume (fun n x => m n x + ‖w n x - v x‖) atTop (fun _ => 0)
    simpa only [Pi.zero_apply, add_zero] using
      ExpandedFA.SingularIntegrals.CZWeak.tendstoInMeasure_add hmLim herr
  apply convergence_of_approximation volume (radialTruncation (convolutionKernel k) f) v
    (fun n => radialTruncation (convolutionKernel k) (g n)) w _ hb hae hmeasure
  intro n
  filter_upwards [ae_maximalTruncation_lt_top (hf.sub (hg n)) (hm _ (hf.sub (hg n)))]
    with x hx ε hε
  have he : ‖radialTruncation (convolutionKernel k) f ε x -
      radialTruncation (convolutionKernel k) (g n) ε x‖ ≤ m n x := by
    rw [← radialTruncation_sub_one hd hK.measurable hK.size hf (hg n) hε x]
    have hs : ‖radialTruncation (convolutionKernel k) (f - g n) ε x‖ₑ ≤
        maximalTruncation (convolutionKernel k) (f - g n) x := le_iSup₂_of_le ε hε le_rfl
    simpa only [m, toReal_enorm] using ENNReal.toReal_mono hx.ne hs
  have h₁ := dist_triangle (radialTruncation (convolutionKernel k) f ε x)
    (radialTruncation (convolutionKernel k) (g n) ε x) (v x)
  have h₂ := dist_triangle (radialTruncation (convolutionKernel k) (g n) ε x) (w n x) (v x)
  rw [← dist_eq_norm] at he
  rw [← dist_eq_norm]
  linarith

/-- Weak type (1,1) and both modes of endpoint convergence for the homogeneous
principal-value convolution. -/
theorem principalValueEndpoint : Specs.AN06.SingularIntegrals.principalValueEndpointType := by
  intro d hd k T hk hT
  obtain ⟨⟨B, hB⟩, ⟨A, hA⟩, _⟩ := homogeneous_kernel_representation hd k T hk hT
  obtain ⟨C₁, _, hext⟩ := full_extension
  obtain ⟨S, _, hS, hw, _⟩ := hext d hd T k B hB
  obtain ⟨Cmax, hm⟩ := maximalTruncation_weak_one d hd T (convolutionKernel k) 1 A hA
  refine ⟨Cmax, C₁ d B ‖T‖₊, S, hS, hw, fun f hf => ?_⟩
  obtain ⟨hmeas, hint, hweak⟩ := hm f hf
  exact ⟨hmeas, hint, hweak,
    endpoint_convergence hd k T hk hT S hS hw hA (fun g hg => (hm g hg).2.2) f hf⟩

end AN06.SingularIntegrals

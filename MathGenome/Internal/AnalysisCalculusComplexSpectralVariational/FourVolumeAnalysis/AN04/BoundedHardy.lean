import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.BoundedHardy
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.H2Limits

open MeasureTheory Filter
open scoped Real Topology ENNReal
open ExpandedFA.PartIV.HardyDisk hiding Disk Circle disk
namespace FourVolumeAnalysis.AN04.BoundedHardy
open HardySpec

local instance : IsProbabilityMeasure dm := by unfold dm; infer_instance

variable {f : Disk → ℂ}

theorem radial_limit {t : HardySpec.Circle} {w : ℂ} (h : NTLimit f t w) :
    Tendsto (fun r => radial f r t) (𝓝[<] (1 : ℝ)) (𝓝 w) := by
  suffices Tendsto (fun r : ℝ => (r : ℂ) * η t) (𝓝[<] (1 : ℝ))
      (𝓝[cone 2 t] (η t)) from (h 2 (by norm_num)).comp this
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have ht : Tendsto (fun r : ℝ => r) (𝓝[<] (1 : ℝ)) (𝓝 1) := nhdsWithin_le_nhds
    simpa using ht.ofReal.mul_const (η t)
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r hr
  have he : ‖η t‖ = 1 := norm_fourier_point 1 t
  refine ⟨radial_point_mem_disk hr.1.le hr.2 t, ?_⟩
  rw [← sub_one_mul, norm_mul, norm_mul, he, ← Complex.ofReal_one,
    ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hr.2.le), abs_of_nonneg hr.1.le]
  linarith [hr.2]

private theorem radial_bound (hf : f ∈ HInf) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (t : HardySpec.Circle) : ‖radial f r t‖ ≤ hInfNorm f := by
  let z : Disk := ⟨_, radial_point_mem_disk hr.1.le hr.2 t⟩
  change ‖extend f z‖ ≤ _
  rw [show extend f z = f z from zeroExtend_apply f z]
  obtain ⟨C, hC⟩ := hf.2
  exact le_ciSup (f := fun x : Disk => ‖f x‖) ⟨C, Set.forall_mem_range.mpr hC⟩ z

private theorem inH2 (hf : f ∈ HInf) : f ∈ Hp 2 := by
  refine ⟨by norm_num, hf.1, (hInfNorm f ^ (2 : ℝ)) ^ (1 / (2 : ℝ)), fun r hr => ?_⟩
  apply Real.rpow_le_rpow (integral_nonneg fun t => Real.rpow_nonneg (norm_nonneg _) _)
    _ (by norm_num)
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  have h := norm_integral_le_of_norm_le (μ := dm)
    (f := fun t => ‖radial f r t‖ ^ (2 : ℝ))
    (integrable_const (hInfNorm f ^ (2 : ℝ))) (Eventually.of_forall fun t => by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact Real.rpow_le_rpow (norm_nonneg _) (radial_bound hf hr t) (by norm_num))
  simpa using h

private theorem radial_cont (hf : f ∈ HInf) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    Continuous (radial f r) := by
  exact hf.1.continuousOn.comp_continuous
    (continuous_const.mul (fourier 1).continuous) (radial_point_mem_disk hr.1.le hr.2)

open CircleMeasure

private theorem eval_bound (b : H2) {C : ℝ} (hc : ∀ᵐ t ∂dm, ‖boundary b t‖ ≤ C)
    (z : Disk) : ‖eval b z‖ ≤ C := by
  have hz : ‖z.val‖ < 1 := by simpa [HardySpec.disk, ExpandedFA.PartIV.HardyDiskSpec.disk] using z.property
  let K := fun t => P z.val (circleEquiv t)
  have mass : (∫ t, K t ∂dm) = 1 :=
    (CircleMeasure.integral_comp (P z.val)).trans (integral_P hz)
  have hi : Integrable K dm := by
    by_contra h
    rw [integral_undef h] at mass
    exact zero_ne_one mass
  change ‖ExpandedFA.PartIV.HardyDiskSpec.eval b z.val‖ ≤ C
  rw [← poisson_evaluation b z.val z.property]
  change ‖∫ t, ((1 - ‖z.val‖ ^ 2) / ‖η t - z.val‖ ^ 2) • boundary b t ∂dm‖ ≤ C
  refine (norm_integral_le_of_norm_le (hi.mul_const C) ?_).trans ?_
  · filter_upwards [hc] with t ht
    have hk : 0 ≤ K t := (P_pos hz _).le
    have he : (1 - ‖z.val‖ ^ 2) / ‖η t - z.val‖ ^ 2 = K t := by
      change (1 - ‖z.val‖ ^ 2) / ‖Hardy.η t - z.val‖ ^ 2 = _
      rw [← coe_circleEquiv]
      rfl
    rw [he, norm_smul, Real.norm_of_nonneg hk]
    exact mul_le_mul_of_nonneg_left ht hk
  · rw [integral_mul_const, mass, one_mul]

private theorem radial_converges (hf : f ∈ HInf) {g : HardySpec.Circle → ℂ}
    (hg : AEStronglyMeasurable g dm) (hb : ∀ᵐ t ∂dm, ‖g t‖ ≤ hInfNorm f)
    (hl : ∀ᵐ t ∂dm, NTLimit f t (g t)) (q : ℝ) (hq : 0 < q) :
    radialLpConvergence q f g := by
  let F := fun r t => ‖radial f r t - g t‖ ^ q
  let C := (hInfNorm f + hInfNorm f) ^ q
  have hr : ∀ᶠ r in 𝓝[<] (1 : ℝ), r ∈ Set.Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsLT (by norm_num)
  have hm : ∀ᶠ r in 𝓝[<] (1 : ℝ), AEStronglyMeasurable (F r) dm := by
    filter_upwards [hr] with r h
    have hc : Continuous (fun x : ℝ => x ^ q) :=
      continuous_iff_continuousAt.mpr fun x => Real.continuousAt_rpow_const x q (.inr hq.le)
    exact hc.comp_aestronglyMeasurable (((radial_cont hf h).aestronglyMeasurable.sub hg).norm)
  have hd : ∀ᶠ r in 𝓝[<] (1 : ℝ), ∀ᵐ t ∂dm, ‖F r t‖ ≤ C := by
    filter_upwards [hr] with r h
    filter_upwards [hb] with t ht
    unfold F
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Real.rpow_le_rpow (norm_nonneg _) ((norm_sub_le _ _).trans
      (add_le_add (radial_bound hf h t) ht)) hq.le
  refine ⟨hq, MemLp.of_bound hg _ hb, ?_, ?_⟩
  · filter_upwards [hm, hd] with r h d
    exact (integrable_const C).mono' h d
  have hlim : ∀ᵐ t ∂dm, Tendsto (fun r => F r t) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    filter_upwards [hl] with t ht
    simpa [F, Real.zero_rpow hq.ne'] using
      ((radial_limit ht).sub_const (g t)).norm.rpow_const (Or.inr hq.le)
  simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
    (f := fun _ => (0 : ℝ)) (fun _ => C) hm hd (integrable_const C) hlim

theorem limits : BoundedHardySpec.limits := by
  intro f hf
  obtain ⟨b, he, _, ha, _⟩ := H2Limits.limits f (inH2 hf)
  let g := HardySpec.star f
  have hl : ∀ᵐ t ∂dm, NTLimit f t (g t) := ha.mono fun _ h => h.2
  have hg : AEStronglyMeasurable g dm :=
    (Lp.memLp (boundary b)).aestronglyMeasurable.congr (ha.mono fun _ h => h.1.symm)
  have hb : ∀ᵐ t ∂dm, ‖g t‖ ≤ hInfNorm f := by
    filter_upwards [hl] with t ht
    apply le_of_tendsto (radial_limit ht).norm
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r hr
    exact radial_bound hf hr t
  have hm : MemLp g ∞ dm := MemLp.of_bound hg _ hb
  refine ⟨hl, hm, le_antisymm ?_ ?_, radial_converges hf hg hb hl⟩
  · simpa [boundaryNorm, g] using eLpNorm_le_of_ae_bound (p := ∞) hg hb
  change ENNReal.ofReal (hInfNorm f) ≤ eLpNorm g ∞ dm
  apply (ENNReal.ofReal_le_iff_le_toReal hm.ne).mpr
  have hc : ∀ᵐ t ∂dm, ‖boundary b t‖ ≤ (eLpNorm g ∞ dm).toReal := by
    filter_upwards [ha, ae_le_eLpNormEssSup (μ := dm) (f := g)] with t ht h
    apply (ENNReal.ofReal_le_iff_le_toReal hm.ne).mp
    rw [eLpNorm_exponent_top hg, ← ht.1, ofReal_norm]
    exact h
  have : Nonempty Disk := ⟨⟨0, Metric.mem_ball_self (by norm_num)⟩⟩
  apply ciSup_le
  intro z
  rw [he z]
  exact eval_bound b hc z

end FourVolumeAnalysis.AN04.BoundedHardy

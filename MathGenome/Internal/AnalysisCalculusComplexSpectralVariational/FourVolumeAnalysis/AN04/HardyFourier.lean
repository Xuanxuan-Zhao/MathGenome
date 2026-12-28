import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.D01_06
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.HardyFourier
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

open MeasureTheory Filter
open scoped Topology ENNReal
open ExpandedFA.PartIV.HardyDisk hiding Disk Circle disk
namespace FourVolumeAnalysis.AN04.HardyFourier
open HardySpec

local instance : IsProbabilityMeasure dm := by unfold dm; infer_instance
local notation "T" => HardySpec.Circle
local notation "R" => 𝓝[<] (1 : ℝ)
variable {f g : Disk → ℂ} {r p : ℝ}

private lemma radialContinuous (hf : holomorphic f) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    Continuous (radial f r) :=
  hf.continuousOn.comp_continuous (continuous_const.mul (fourier 1).continuous)
    (radial_point_mem_disk hr.1.le hr.2)

private lemma dilation (hf : holomorphic f) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    DifferentiableOn ℂ (fun w : ℂ => extend f (r * w)) (closure disk) := by
  refine hf.comp (f := fun w : ℂ => (r : ℂ) * w) (by fun_prop) ?_
  intro w hw
  have h : ‖w‖ ≤ 1 := by
    simpa using (Metric.closure_ball_subset_closedBall hw : w ∈ Metric.closedBall (0 : ℂ) 1)
  change (r : ℂ) * w ∈ Metric.ball (0 : ℂ) 1
  rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hr.1]
  exact (mul_le_of_le_one_right hr.1.le h).trans_lt hr.2

private lemma negativeRadial (hf : holomorphic f) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (k : ℤ) (hk : k < 0) : fourierCoeff (radial f r) k = 0 := by
  let n := (-k).toNat
  have hn : n ≠ 0 := by unfold n; omega
  have he : -k = (n : ℤ) := by unfold n; omega
  let F := fun w : ℂ => w ^ n * extend f (r * w)
  have hd : DifferentiableOn ℂ F (closure disk) :=
    (differentiableOn_id.pow n).mul (dilation hf hr)
  have hc : DiffContOnCl ℂ F (Metric.ball 0 |(1 : ℝ)|) := by
    rw [abs_one]
    exact hd.diffContOnCl
  unfold fourierCoeff
  rw [he]
  simp_rw [fourier_nat_power, smul_eq_mul]
  exact (circle_integral_eq_average F).trans (hc.circleAverage.trans (by simp [F, hn]))

private lemma poissonRadial (hf : holomorphic f) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (z : Disk) :
    (∫ t, poissonKernelMap z t * radial f r t ∂dm) = extend f (r * z.val) := by
  have h := (dilation hf hr).diffContOnCl.circleAverage_poissonKernel_smul' z.property
  rw [← circle_integral_eq_average] at h
  simpa only [sub_zero, norm_fourier_point, one_pow, Complex.real_smul] using! h

private lemma mp_eq (hf : holomorphic f) (hp : 0 < p) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    Mp p f r = lpNorm (radial f r) (ENNReal.ofReal p) dm := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top (radialContinuous hf hr).aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le, ← one_div]
  rfl

private lemma hpOne (hf : f ∈ Hp p) (hp : 1 ≤ p) : f ∈ Hp 1 := by
  obtain ⟨hp0, hd, C, hC⟩ := hf
  refine ⟨zero_lt_one, hd, C, fun r hr => le_trans ?_ (hC r hr)⟩
  rw [mp_eq hd zero_lt_one hr, mp_eq hd hp0 hr, ← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono
    ((radialContinuous hd hr).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      (μ := dm) (p := ENNReal.ofReal p)).eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hp))

private lemma extend_linear (c : ℂ) :
    extend (c • f + g) = c • extend f + extend g := by
  funext z
  simp only [Pi.add_apply, Pi.smul_apply, HardySpec.extend, ExpandedFA.PartIV.HardyDiskSpec.zeroExtend]
  split <;> simp

private lemma holo_linear (hf : holomorphic f) (hg : holomorphic g) (c : ℂ) :
    holomorphic (c • f + g) := by
  unfold holomorphic
  rw [extend_linear]
  exact (hf.const_smul c).add hg

private lemma hp_linear (hf : f ∈ Hp p) (hg : g ∈ Hp p) (hp : 1 ≤ p) (c : ℂ) :
    c • f + g ∈ Hp p := by
  obtain ⟨h, hd, C, hC⟩ := hf
  obtain ⟨_, he, D, hD⟩ := hg
  have hl := holo_linear hd he c
  refine ⟨h, hl, ‖c‖ * C + D, fun r hr => ?_⟩
  have eq : radial (c • f + g) r = c • radial f r + radial g r := by
    funext t
    simp only [radial, extend_linear, Pi.add_apply, Pi.smul_apply]
  rw [mp_eq hl h hr, eq]
  have hm : MemLp (radial g r) (ENNReal.ofReal p) dm :=
    (radialContinuous he hr).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine (lpNorm_add_le' hm (by simpa using ENNReal.ofReal_le_ofReal hp)).trans ?_
  rw [lpNorm_const_smul, ← mp_eq hd h hr, ← mp_eq he h hr]
  exact add_le_add (mul_le_mul_of_nonneg_left (hC r hr) (norm_nonneg c)) (hD r hr)

private lemma star_linear
    (hf : ∀ᵐ t ∂dm, NTLimit f t (HardySpec.star f t))
    (hg : ∀ᵐ t ∂dm, NTLimit g t (HardySpec.star g t)) (c : ℂ) :
    HardySpec.star (c • f + g) =ᵐ[dm] c • HardySpec.star f + HardySpec.star g := by
  filter_upwards [hf, hg] with t ht hu
  apply H2Limits.star_eq_of_nt
  intro A hA
  rw [extend_linear]
  exact ((ht A hA).const_smul c).add (hu A hA)

private lemma pairing (hf : holomorphic f) (hl : radialLpConvergence 1 f (HardySpec.star f))
    (K : C(T, ℂ)) :
    Tendsto (fun r => ∫ t, K t * radial f r t ∂dm) R
      (𝓝 (∫ t, K t * HardySpec.star f t ∂dm)) := by
  have hi : Integrable (HardySpec.star f) dm := hl.2.1.integrable (by simp)
  have hb : ∀ᵐ t ∂dm, ‖K t‖ ≤ ‖K‖ := Eventually.of_forall K.norm_coe_le_norm
  have hk := hi.bdd_mul K.continuous.aestronglyMeasurable hb
  have ht : Tendsto (fun r => ∫ t, ‖radial f r t - HardySpec.star f t‖ ∂dm) R (𝓝 0) := by
    simpa only [Real.rpow_one] using hl.2.2.2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hu := ht.const_mul ‖K‖
  rw [mul_zero] at hu
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hu
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
  have hj := (radialContinuous hf hr).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _) (μ := dm)
  rw [← integral_sub (hj.bdd_mul K.continuous.aestronglyMeasurable hb) hk,
    ← integral_const_mul]
  apply norm_integral_le_of_norm_le ((hj.sub hi).norm.const_mul ‖K‖)
  filter_upwards [hb] with t h
  simp only [Pi.sub_apply, ← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

private lemma evaluation (hf : holomorphic f) (hl : radialLpConvergence 1 f (HardySpec.star f)) :
    (∀ k : ℤ, k < 0 → fourierCoeff (HardySpec.star f) k = 0) ∧
    ∀ z : Disk, f z = ∫ t, CircleMeasureSpec.P z (CircleMeasureSpec.circleEquiv t) •
      HardySpec.star f t ∂dm := by
  constructor
  · intro k hk
    refine tendsto_nhds_unique (pairing hf hl (fourier (-k))) ?_
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
    exact (negativeRadial hf hr k hk).symm
  intro z
  have ht : Tendsto (fun r : ℝ => (r : ℂ) * z.val) R (𝓝 z.val) := by
    have ha : Tendsto (fun r : ℝ => r) R (𝓝 1) := nhdsWithin_le_nhds
    simpa using ha.ofReal.mul_const z.val
  have hc := (hf.continuousOn.continuousAt
    (Metric.isOpen_ball.mem_nhds z.property)).tendsto.comp ht
  rw [show extend f z = f z from zeroExtend_apply f z] at hc
  refine Eq.trans (tendsto_nhds_unique hc ((pairing hf hl (poissonKernelMap z)).congr' ?_)) ?_
  · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
    exact poissonRadial hf hr z
  · apply integral_congr_ae
    filter_upwards with t
    change _ = ((1 - ‖z.val‖ ^ 2) / ‖(CircleMeasure.circleEquiv t : ℂ) - z.val‖ ^ 2) • _
    rw [CircleMeasure.coe_circleEquiv, Complex.real_smul]
    rfl

theorem boundaryEmbedding : HardyFourierSpec.boundaryEmbedding := by
  obtain ⟨finite, bounded⟩ := D01_06.boundaryLimits
  constructor
  · intro p hp
    constructor
    · intro f hf g hg c
      exact ⟨hp_linear hf hg hp c, star_linear (finite hf).1 (finite hg).1 c⟩
    · intro f hf
      obtain ⟨_, hlim, hnorm, _⟩ := finite hf
      exact ⟨hlim.2.1, hnorm, evaluation hf.2.1 (finite (hpOne hf hp)).2.1⟩
  · constructor
    · intro f hf g hg c
      refine ⟨⟨holo_linear hf.1 hg.1 c, ?_⟩, star_linear (bounded f hf).1 (bounded g hg).1 c⟩
      obtain ⟨C, hC⟩ := hf.2
      obtain ⟨D, hD⟩ := hg.2
      refine ⟨‖c‖ * C + D, fun z => ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul]
      exact add_le_add (mul_le_mul_of_nonneg_left (hC z) (norm_nonneg c)) (hD z)
    · intro f hf
      obtain ⟨_, hm, hn, hl⟩ := bounded f hf
      exact ⟨hm, hn, evaluation hf.1 (hl 1 zero_lt_one)⟩

end FourVolumeAnalysis.AN04.HardyFourier

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Algebra.QuadraticDiscriminant
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.PotentialBound
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.AreaKernel
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

open MeasureTheory Metric Filter
open scoped ENNReal Topology
namespace FourVolumeAnalysis.AN04.PotentialBound

/-- Integrate the nonnegative square with weight ‖k‖ and take the discriminant.
This also covers zero total weight. -/
private lemma weighted {h k : ℂ → ℂ} (hk : Integrable k volume)
    (hi : Integrable (fun w => k w * h w) volume)
    (hj : Integrable (fun w => ‖h w‖ ^ 2 * ‖k w‖) volume) :
    ‖∫ w, k w * h w‖ ^ 2 ≤ (∫ w, ‖k w‖) * ∫ w, ‖h w‖ ^ 2 * ‖k w‖ := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2).trans ?_
  have hq : ∀ t : ℝ, 0 ≤ (∫ w, ‖k w‖) * (t * t) +
      (-2 * ∫ w, ‖k w * h w‖) * t + ∫ w, ‖h w‖ ^ 2 * ‖k w‖ := by
    intro t
    rw [← integral_mul_const, ← integral_const_mul, ← integral_mul_const,
      ← integral_add (hk.norm.mul_const _) ((hi.norm.const_mul _).mul_const _),
      ← integral_add (f := fun w => ‖k w‖ * (t*t) + -2 * ‖k w * h w‖ * t) ((hk.norm.mul_const (t*t)).add ((hi.norm.const_mul (-2)).mul_const t)) hj]
    apply integral_nonneg
    intro w
    simp only [norm_mul]
    convert mul_nonneg (norm_nonneg (k w)) (sq_nonneg (t - ‖h w‖)) using 1
    ring
  have hd := discrim_le_zero hq
  unfold discrim at hd
  linarith

private lemma norm_sq {f : ℂ → ℂ} (hf : MemLp f 2 volume) :
    (eLpNorm f 2 volume).toReal ^ 2 = ∫ w, ‖f w‖ ^ 2 := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← one_div, ← Real.sqrt_eq_rpow]
  rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]

private lemma young {h k : ℂ → ℂ} (hh : MemLp h 2 volume)
    (hi : Integrable h volume) (hk : Integrable k volume) :
    (∀ᵐ z ∂volume, Integrable (fun w => k (z-w) * h w) volume) ∧
    MemLp (fun z => ∫ w, k (z-w) * h w) 2 volume ∧
    eLpNorm (fun z => ∫ w, k (z-w) * h w) 2 volume ≤
      eLpNorm k 1 volume * eLpNorm h 2 volume := by
  let L := (ContinuousLinearMap.mul ℂ ℂ).flip
  let M := ContinuousLinearMap.mul ℝ ℝ
  let v := fun z : ℂ => ∫ w, k (z-w) * h w
  let A := ∫ w, ‖k w‖
  let g := fun w => ‖h w‖ ^ 2
  have hg : Integrable g volume := (memLp_two_iff_integrable_sq_norm hh.aestronglyMeasurable).mp hh
  have he : ∀ᵐ z ∂volume, Integrable (fun w => k (z-w) * h w) volume :=
    hi.ae_convolution_exists L hk
  refine ⟨he, ?_⟩
  have hm : AEStronglyMeasurable v volume := hi.1.convolution L hk.1
  have hb := (hg.integrable_convolution M hk.norm).const_mul A
  have hle : ∀ᵐ z ∂volume, ‖v z‖ ^ 2 ≤ A * convolution g (fun w => ‖k w‖) M volume z := by
    filter_upwards [he, hg.ae_convolution_exists M hk.norm] with z hz hz'
    have hw := weighted (h := h) (hk.comp_sub_left z) hz hz'
    rw [integral_sub_left_eq_self (fun w => ‖k w‖) volume z] at hw
    exact hw
  have hv : Integrable (fun z => ‖v z‖ ^ 2) volume := by
    apply hb.mono' (hm.norm.pow 2)
    filter_upwards [hle] with z hz
    rwa [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _)]
  have hv2 := (memLp_two_iff_integrable_sq_norm hm).mpr hv
  refine ⟨hv2, ?_⟩
  apply (ENNReal.toReal_le_toReal hv2.eLpNorm_ne_top
    (ENNReal.mul_ne_top (memLp_one_iff_integrable.mpr hk).eLpNorm_ne_top hh.eLpNorm_ne_top)).mp
  rw [ENNReal.toReal_mul, eLpNorm_one_eq_lintegral_enorm hk.1,
    ← integral_norm_eq_lintegral_enorm hk.1]
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_sq hv2, mul_pow, norm_sq hh]
  refine (integral_mono_ae hv hb hle).trans_eq ?_
  rw [integral_const_mul, integral_convolution M hg hk.norm]
  change A * ((∫ w, ‖h w‖ ^ 2) * A) = A ^ 2 * _
  ring

private lemma trunc_integrable (R : ℝ) :
    Integrable ((ball (0 : ℂ) R).indicator cauchyKernel) volume := by
  have ht := (AreaKernel.locallyIntegrable_cauchyKernel_sub 0).integrableOn_isCompact
    (isCompact_closedBall (0 : ℂ) R)
  have hn : IntegrableOn (fun w => -cauchyKernel (0 - w)) (closedBall (0 : ℂ) R) volume := ht.neg
  simp only [zero_sub, cauchyKernel, mul_neg, div_neg, neg_neg] at hn
  exact (hn.mono_set ball_subset_closedBall).integrable_indicator measurableSet_ball

private lemma trunc_eq {h : ℂ → ℂ} {a z : ℂ} {r R : ℝ}
    (hs : ∀ᵐ w ∂volume, w ∉ closedBall a r → h w = 0)
    (hd : ∀ w ∈ closedBall a r, z - w ∈ ball (0 : ℂ) R) :
    (fun w => (ball (0 : ℂ) R).indicator cauchyKernel (z-w) * h w) =ᵐ[volume]
      (fun w => cauchyKernel (z-w) * h w) := by
  filter_upwards [hs] with w hw
  by_cases hmem : w ∈ closedBall a r
  · rw [Set.indicator_of_mem (hd w hmem)]
  · simp [hw hmem]

/-- A single truncation radius works for the entire evaluation disk. -/
theorem differences_mem_ball (a b : ℂ) (r s : ℝ) :
    ∀ z ∈ closedBall b s, ∀ w ∈ closedBall a r,
      z - w ∈ ball (0 : ℂ) (s + dist b a + r + 1) := by
  intro z hz w hw
  rw [mem_ball, dist_zero_right, ← dist_eq_norm]
  have hz' := mem_closedBall.mp hz
  have hw' := mem_closedBall.mp hw
  rw [dist_comm w a] at hw'
  linarith [dist_triangle z b a, dist_triangle z a w]

theorem potential_bound : Expected.potential_bound := by
  intro h a b r s R hh hs hd
  have hi : Integrable h volume := by
    let : IsFiniteMeasure (volume.restrict (closedBall a r)) :=
      ⟨by simpa using (isCompact_closedBall a r).measure_lt_top (μ := volume)⟩
    have ht : IntegrableOn h (closedBall a r) volume :=
      (hh.restrict (closedBall a r)).integrable (by norm_num)
    apply (ht.integrable_indicator measurableSet_closedBall).congr
    filter_upwards [hs] with w hw
    by_cases hm : w ∈ closedBall a r <;> simp [hm, hw]
  obtain ⟨he, hv, hb⟩ := young hh hi (trunc_integrable R)
  have heq : (fun z => ∫ w, (ball (0 : ℂ) R).indicator cauchyKernel (z-w) * h w)
      =ᵐ[volume.restrict (closedBall b s)] cauchyPotential h := by
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
    exact integral_congr_ae (trunc_eq hs (hd z hz))
  refine ⟨trunc_integrable R, ?_, (hv.restrict _).ae_eq heq, ?_⟩
  · filter_upwards [ae_restrict_of_ae he, ae_restrict_mem measurableSet_closedBall] with z hz hz'
    exact hz.congr (trunc_eq hs (hd z hz'))
  · rw [← eLpNorm_congr_ae heq]
    exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans hb

private lemma continuous_integral {h k : ℂ → ℂ} (hh : MemLp h ⊤ volume)
    (hk : Integrable k volume) : Continuous (fun z => ∫ w, k (z-w) * h w) := by
  let T : ℂ → C(ℂ, ℂ) := fun z => ⟨fun w => z-w, by fun_prop⟩
  have ht : Continuous T :=
    ContinuousMap.continuous_of_continuous_uncurry T (continuous_fst.sub continuous_snd)
  have hp : ∀ z, MeasurePreserving (T z) volume volume :=
    fun z => volume.measurePreserving_sub_left z
  have hk1 := memLp_one_iff_integrable.mpr hk
  let F := fun z => Lp.compMeasurePreserving (T z) (hp z) (hk1.toLp k)
  have hc : Continuous F :=
    continuous_const.compMeasurePreservingLp ht hp (by simp)
  have he : ∀ z, ⇑(F z) =ᵐ[volume] fun w => k (z-w) := fun z =>
    (Lp.coeFn_compMeasurePreserving _ (hp z)).trans
      (hk1.coeFn_toLp.comp_tendsto (hp z).quasiMeasurePreserving.tendsto_ae)
  have hi := fun z => (hk.comp_sub_left z).mul_bdd hh.aestronglyMeasurable
    (ae_le_lpNorm_exponent_top hh)
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_iff_dist_tendsto_zero.mpr
  have htend : Tendsto (fun z => ‖F z - F x‖ * lpNorm h ⊤ volume) (𝓝 x) (𝓝 0) := by
    simpa using ((hc.continuousAt (x := x)).tendsto.sub
      (tendsto_const_nhds (x := F x))).norm.mul_const (lpNorm h ⊤ volume)
  refine squeeze_zero (fun _ => dist_nonneg) (fun z => ?_) htend
  rw [dist_eq_norm, ← integral_sub (hi z) (hi x), L1.norm_eq_integral_norm,
    ← integral_mul_const]
  apply norm_integral_le_of_norm_le ((L1.integrable_coeFn (F z - F x)).norm.mul_const _)
  filter_upwards [Lp.coeFn_sub (F z) (F x), he z, he x, ae_le_lpNorm_exponent_top hh]
    with w hw hz hx hb
  rw [hw, Pi.sub_apply, hz, hx, ← sub_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)

theorem potential_continuous : Expected.potential_continuous := by
  intro h a r hh hs
  have aux : ∀ x : ℂ, ∃ R : ℝ, ∀ᶠ z in 𝓝 x, ∀ w ∈ closedBall a r,
      z - w ∈ ball (0 : ℂ) R := by
    intro x
    refine ⟨1 + dist x a + r, ?_⟩
    filter_upwards [ball_mem_nhds x zero_lt_one] with z hz w hw
    rw [mem_ball, dist_zero_right, ← dist_eq_norm]
    exact (dist_triangle z a w).trans_lt (add_lt_add_of_lt_of_le
      ((dist_triangle z x a).trans_lt (add_lt_add_left (mem_ball.mp hz) _))
      (by rw [dist_comm]; exact mem_closedBall.mp hw))
  constructor
  · intro z
    obtain ⟨R, hR⟩ := aux z
    exact (((trunc_integrable R).comp_sub_left z).mul_bdd hh.aestronglyMeasurable
      (ae_le_lpNorm_exponent_top hh)).congr (trunc_eq hs hR.self_of_nhds)
  · apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨R, hR⟩ := aux x
    apply (continuous_integral hh (trunc_integrable R)).continuousAt.congr
    filter_upwards [hR] with z hz
    exact integral_congr_ae (trunc_eq hs hz)

end FourVolumeAnalysis.AN04.PotentialBound

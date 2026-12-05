import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Hardy.PoissonSquareEnergy
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Hardy.PoissonPairing
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.MeasureTheory.Integral.PeakFunction

noncomputable section

open MeasureTheory hiding convolution
open Set Filter Metric
open scoped Topology ContDiff FourierTransform
open Specs.AN06.Fourier (Euclidean)
open Specs.AN06.Convolution (convolution)

namespace FourierAN06.Hardy

open private kernel_bound weight_eq weight_integrable heightDerivative_eq radialPower
  deriv_kernel_eq_normal convolution_fixed hasFDerivAt_radialPower from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Hardy.PoissonSquareEnergy

abbrev poissonReproducingKernel : Specs.FourierAN06.Hardy.poissonReproducingKernelType := Specs.FourierAN06.Hardy.poissonReproducingKernel
abbrev poissonBoundaryPairing : Specs.FourierAN06.Hardy.poissonBoundaryPairingType :=
  @Specs.FourierAN06.Hardy.poissonBoundaryPairing
abbrev poissonWindowPairing : Specs.FourierAN06.Hardy.poissonWindowPairingType :=
  @Specs.FourierAN06.Hardy.poissonWindowPairing

private abbrev D := poissonHeightDerivativeKernel
private abbrev L (d : ℕ) (s : ℝ) (z : Euclidean d) := poissonReproducingKernel d s z
private abbrev c := P201Specs.Elliptic.HalfSpaceLift.poissonConstant

private lemma reproducingKernel_eq {d : ℕ} {s : ℝ} (hs : 0 < s) (z : Euclidean d) :
    L d s z = c d * ((d : ℝ)+1) * (2*s)^3 *
      radialPower (2*s) (-((d : ℝ)+1)/2-1) z := by
  change poissonKernel d (2*s) z - poissonHeightDerivativeKernel d (2*s) z = _
  rw [heightDerivative_eq (by positivity)]
  change c d * (2*s) * radialPower (2*s) (-((d : ℝ)+1)/2) z - _ = _
  ring

private lemma reproducingKernel_nonneg {d : ℕ} {s : ℝ} (hs : 0 < s) (z : Euclidean d) :
    0 ≤ L d s z := by
  rw [reproducingKernel_eq hs]
  have hc := (P201.Elliptic.HalfSpaceLift.constant_pos d).le
  have hp : 0 ≤ radialPower (2*s) (-((d : ℝ)+1)/2-1) z :=
    Real.rpow_nonneg (by positivity) _
  positivity

private lemma reproducingKernel_continuousOn (d : ℕ) :
    ContinuousOn (fun p : ℝ × Euclidean d => L d p.1 p.2) (Ioi 0 ×ˢ univ) := by
  refine ContinuousOn.congr ?_ (fun p hp => reproducingKernel_eq hp.1 p.2)
  have h : Continuous (fun p : ℝ × Euclidean d => (2*p.1)^2 + ‖p.2‖^2) :=
    ((continuous_const.mul continuous_fst).pow 2).add (continuous_snd.norm.pow 2)
  refine ((continuous_const.mul ((continuous_const.mul continuous_fst).pow 3)).continuousOn).mul ?_
  apply h.continuousOn.rpow_const
  intro p hp
  left
  have hp' : 0 < p.1 := hp.1
  positivity

private lemma reproducingKernel_continuous {d : ℕ} {s : ℝ} (hs : 0 < s) :
    Continuous (L d s) := by
  have h := (reproducingKernel_continuousOn d).comp
    (continuous_const.prodMk continuous_id).continuousOn
    (show MapsTo (fun z : Euclidean d => (s,z)) univ (Ioi 0 ×ˢ univ) from
      fun z _ => ⟨hs, mem_univ z⟩)
  exact continuousOn_univ.mp h

theorem poissonReproducingKernelFourier :
    Specs.FourierAN06.Hardy.poissonReproducingKernelFourierStatement := by
  intro d hd s hs
  have hu : 0 < 2 * s := by positivity
  obtain ⟨hp, hm, _, hP⟩ := poissonKernelMassAndFourier hd hu
  obtain ⟨_, hdi, hD⟩ := poissonDerivativeMultipliers hd hu
  have hF (ξ : Euclidean d) :
      P201Specs.fourierIntegral (fun z => (L d s z : ℂ)) ξ =
        ((1 + 4 * Real.pi * s * ‖ξ‖ : ℝ) : ℂ) *
          (Real.exp (-4 * Real.pi * s * ‖ξ‖) : ℂ) := by
    have hf : P201Specs.fourierIntegral (fun z => (L d s z : ℂ)) ξ =
        P201Specs.fourierIntegral (fun z => (poissonKernel d (2*s) z : ℂ)) ξ -
          P201Specs.fourierIntegral (fun z => (D d (2*s) z : ℂ)) ξ := by
      change (∫ z, P201Specs.fourierPhase z ξ *
        ((poissonKernel d (2*s) z - D d (2*s) z : ℝ) : ℂ)) = _
      simp_rw [Complex.ofReal_sub, mul_sub]
      exact integral_sub (P201.Elliptic.HalfSpaceLift.phase_integrable hp.ofReal ξ)
        (P201.Elliptic.HalfSpaceLift.phase_integrable hdi.ofReal ξ)
    rw [hf]
    rw [hP ξ, hD ξ]
    rw [show -2*Real.pi*(2*s)*‖ξ‖ = -4*Real.pi*s*‖ξ‖ by ring]
    push_cast
    ring
  refine ⟨hp.sub hdi, ?_, hF⟩
  have hz := hF (0 : Euclidean d)
  have hz' : (∫ z, (L d s z : ℂ)) = 1 := by
    simpa [P201Specs.fourierIntegral, P201Specs.fourierPhase] using hz
  rw [integral_complex_ofReal (f := fun z : Euclidean d => L d s z)] at hz'
  exact_mod_cast hz'

private lemma heightKernel_bound {d : ℕ} {C t : ℝ} (_ht : 0 < t)
    (h : ∀ z : Euclidean d,
      Real.sqrt (‖t • fderiv ℝ (poissonKernel d t) z‖^2 + ‖D d t z‖^2) ≤
        C * t / (t+‖z‖)^(d+1)) (z : Euclidean d) :
    ‖D d t z‖ ≤ C * t / (t + ‖z‖)^(d+1) :=
  (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left
    (sq_nonneg ‖t • fderiv ℝ (poissonKernel d t) z‖))).trans (h z)

private lemma reproducingKernel_bound {d : ℕ} (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {s : ℝ}, 0 < s → ∀ z : Euclidean d,
      ‖L d s z‖ ≤ C * (2*s) / (2*s+‖z‖)^(d+1) := by
  obtain ⟨C,hC,h⟩ := poissonKernelGradientBounds hd
  refine ⟨c d * 2^(d+1) + C, add_nonneg (mul_nonneg
    (P201.Elliptic.HalfSpaceLift.constant_pos d).le (by positivity)) hC, ?_⟩
  intro s hs z
  have hu : 0 < 2*s := by positivity
  change ‖poissonKernel d (2*s) z - D d (2*s) z‖ ≤ _
  calc
    _ ≤ ‖poissonKernel d (2*s) z‖ + ‖D d (2*s) z‖ := norm_sub_le _ _
    _ ≤ _ := by
      rw [add_mul, add_div]
      exact add_le_add (kernel_bound hu z) (heightKernel_bound hu (fun y => (h hu y).1) z)

private lemma reproducingKernel_norm_integral {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s) :
    (∫ z, ‖L d s z‖) = 1 := by
  simp_rw [Real.norm_of_nonneg (reproducingKernel_nonneg hs _)]
  exact (poissonReproducingKernelFourier hd hs).2.1

private lemma div_pow_le {n : ℕ} {A u v K : ℝ}
    (hA : 0 ≤ A) (hu : 0 < u) (hv : 0 < v) (h : v ≤ K*u) :
    A / u^n ≤ (A*K^n) / v^n := by
  apply (div_le_div_iff₀ (pow_pos hu _) (pow_pos hv _)).2
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv.le h _) hA

private lemma norm_sub_bound {d : ℕ} (x y : Euclidean d) :
    ‖x‖ ≤ ‖x-y‖ + ‖y‖ := by
  simpa using (norm_add_le (x-y) y)

private lemma reproducing_tail_pointwise {d : ℕ} {C s δ : ℝ} (hC : 0 ≤ C)
    (hs : 0 < s) (hδ : 0 < δ)
    (h : ∀ z : Euclidean d, ‖L d s z‖ ≤ C*(2*s)/(2*s+‖z‖)^(d+1))
    {z : Euclidean d} (hz : δ ≤ ‖z‖) :
    ‖L d s z‖ ≤ s * ((2*C) * (1 + δ⁻¹)^(d+1)) * poissonWeight z := by
  have hbase : 1 + ‖z‖ ≤ (1 + δ⁻¹) * (2*s+‖z‖) := by
    have hinv : 1 ≤ δ⁻¹ * ‖z‖ := (one_le_inv_mul₀ hδ).2 hz
    nlinarith [mul_nonneg (inv_nonneg.mpr hδ.le) hs.le]
  refine (h z).trans ?_
  rw [weight_eq, ← div_eq_mul_inv]
  exact (div_pow_le (by positivity : 0 ≤ C*(2*s)) (by positivity) (by positivity)
    hbase).trans_eq (by congr 1; ring)

theorem poissonReproducingKernelApproximation :
    Specs.FourierAN06.Hardy.poissonReproducingKernelApproximationStatement := by
  intro d hd
  refine ⟨⟨1, zero_le_one, fun s hs _ => (reproducingKernel_norm_integral hd hs).le⟩, ?_⟩
  intro δ hδ
  obtain ⟨C,hC,h⟩ := reproducingKernel_bound hd
  let T : Set (Euclidean d) := {z | δ ≤ ‖z‖}
  have hT : MeasurableSet T := (isClosed_le continuous_const continuous_norm).measurableSet
  let A : ℝ := (2*C)*(1+δ⁻¹)^(d+1)
  have hlim : Tendsto (fun s : ℝ => s * (A * (∫ z in T, poissonWeight z)))
      (𝓝[>] 0) (𝓝 0) := by
    have hs0 : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using hs0.mul_const (A * (∫ z in T, poissonWeight z))
  apply squeeze_zero' _ _ hlim
  · exact Eventually.of_forall fun s => integral_nonneg fun _ => norm_nonneg _
  · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    rw [← mul_assoc, ← integral_const_mul]
    exact setIntegral_mono_on (poissonReproducingKernelFourier hd hs).1.norm.integrableOn
      ((weight_integrable d).const_mul _).integrableOn hT
      (fun z hz => reproducing_tail_pointwise hC hs hδ (h hs) hz)

private lemma test_pointwise_limit {d : ℕ} (hd : 1 ≤ d) {a : Euclidean d → ℂ}
    (ha : Continuous a) (hc : HasCompactSupport a) (x : Euclidean d) :
    Tendsto (fun s => convolution (L d s) a x) (𝓝[>] 0) (𝓝 (a x)) := by
  let g : Euclidean d → ℂ := fun z => a (x-z)
  have hg : Integrable g volume := (integrable_comp_sub_left a x).2
    (ha.integrable_of_hasCompactSupport hc)
  have hgc : Continuous g := ha.comp (continuous_const.sub continuous_id)
  obtain ⟨C,hC,hL⟩ := reproducingKernel_bound hd
  have hball : Tendsto (fun s => ∫ z in ball (0 : Euclidean d) 1, L d s z)
      (𝓝[>] 0) (𝓝 1) := by
    have htail := (poissonReproducingKernelApproximation hd).2 1 zero_lt_one
    have hlim := (tendsto_const_nhds (x := (1 : ℝ)) (f := 𝓝[>] (0 : ℝ))).sub htail
    simp only [sub_zero] at hlim
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    have hi := (poissonReproducingKernelFourier hd hs).1
    have hm := (poissonReproducingKernelFourier hd hs).2.1
    have he : {z : Euclidean d | (1 : ℝ) ≤ ‖z‖} = (ball 0 1)ᶜ := by
      ext z
      simp [mem_ball, not_lt]
    simp_rw [he, Real.norm_of_nonneg (reproducingKernel_nonneg hs _)]
    have hadd := integral_add_compl
      (show MeasurableSet (ball (0 : Euclidean d) 1) from isOpen_ball.measurableSet) hi
    rw [hm] at hadd
    linarith only [hadd]
  have hx : Tendsto g (𝓝 0) (𝓝 (a x)) := by
    simpa only [g, sub_zero] using (hgc.continuousAt (x := 0)).tendsto
  apply tendsto_integral_peak_smul_of_integrable_of_tendsto (x₀ := (0 : Euclidean d))
    isOpen_ball.measurableSet (ball_mem_nhds _ zero_lt_one)
    (measure_ball_lt_top.ne) _ _ hball _ hg hx
  · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s) using reproducingKernel_nonneg hs
  · intro u hu h0
    obtain ⟨δ,hδ,hu'⟩ := Metric.isOpen_iff.mp hu 0 h0
    apply tendstoUniformlyOn_iff.mpr
    intro ε hε
    have hlim : Tendsto (fun s : ℝ => C*(2*s)/δ^(d+1)) (𝓝[>] 0) (𝓝 0) := by
      have hs0 : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using ((hs0.const_mul 2).const_mul C).div_const (δ^(d+1))
    filter_upwards [self_mem_nhdsWithin, (tendsto_order.mp hlim).2 ε hε] with s (hs : 0 < s) hεs z hz
    have hz' : δ ≤ ‖z‖ := le_of_not_gt (fun h => hz (hu' (by simpa using h)))
    change dist 0 (L d s z) < ε
    rw [dist_zero_left]
    exact (hL hs z).trans_lt ((div_le_div_of_nonneg_left (by positivity)
      (pow_pos hδ _) (pow_le_pow_left₀ hδ.le (by linarith) _)).trans_lt hεs)
  · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    exact (reproducingKernel_continuous hs).aestronglyMeasurable

private lemma compact_test_bound {d : ℕ} {a : Euclidean d → ℂ}
    (ha : Continuous a) (hc : HasCompactSupport a) :
    ∃ B M : ℝ, 1 ≤ B ∧ 0 ≤ M ∧ (∀ y, ‖a y‖ ≤ M) ∧ (∀ y, B < ‖y‖ → a y = 0) := by
  obtain ⟨B,hB⟩ := hc.isBounded.subset_closedBall (0 : Euclidean d)
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuous ha
  refine ⟨max 1 B, max 0 M, le_max_left .., le_max_left ..,
    fun y => (hM y).trans (le_max_right ..), ?_⟩
  intro y hy
  by_contra hy'
  have hmem : y ∈ Function.support a := hy'
  have hnorm : ‖y‖ ≤ B := by simpa using hB (subset_closure hmem)
  exact hy.not_ge (hnorm.trans (le_max_right ..))

private lemma test_small_bound {d : ℕ} (hd : 1 ≤ d) {a : Euclidean d → ℂ}
    (ha : Continuous a) (hc : HasCompactSupport a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ x,
      ‖convolution (L d s) a x‖ ≤ C * poissonWeight x := by
  obtain ⟨B,M,hB,hM,haM,haB⟩ := compact_test_bound ha hc
  obtain ⟨C,hC,hL⟩ := reproducingKernel_bound hd
  let A := 2*C*4^(d+1)
  let J := ∫ y, ‖a y‖
  have hi := ha.integrable_of_hasCompactSupport (μ := volume) hc
  have hJ : 0 ≤ J := integral_nonneg fun _ => norm_nonneg _
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨M*(1+2*B)^(d+1)+A*J, by positivity, ?_⟩
  intro s hs hs1 x
  have hw : 0 ≤ poissonWeight x := by rw [weight_eq]; positivity
  by_cases hx : ‖x‖ ≤ 2*B
  · have hb : ‖convolution (L d s) a x‖ ≤ M := by
      refine (norm_integral_le_of_norm_le
        ((poissonReproducingKernelFourier hd hs).1.norm.mul_const M)
        (Eventually.of_forall fun z => ?_)).trans_eq ?_
      · rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (haM _) (norm_nonneg _)
      · rw [integral_mul_const, reproducingKernel_norm_integral hd hs, one_mul]
    refine hb.trans ((?_ : M ≤ (M*(1+2*B)^(d+1))*poissonWeight x).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg hA hJ)) hw))
    rw [weight_eq, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) hM
  · rw [convolution_fixed]
    have hb : ∀ y, ‖L d s (x-y) • a y‖ ≤ (A*poissonWeight x) * ‖a y‖ := by
      intro y
      by_cases hy : B < ‖y‖
      · simp [haB y hy]
      · rw [norm_smul]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        have hbase : 1 + ‖x‖ ≤ 4*(2*s+‖x-y‖) := by
          linarith [norm_sub_bound x y, le_of_not_gt hy, lt_of_not_ge hx]
        refine (hL hs (x-y)).trans ?_
        rw [weight_eq, ← div_eq_mul_inv]
        refine (div_pow_le (by positivity : 0 ≤ C*(2*s)) (by positivity) (by positivity)
          hbase).trans ?_
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
          (by positivity)
        nlinarith [mul_nonneg hC (sub_nonneg.mpr hs1)]
    calc
      _ ≤ ∫ y, (A*poissonWeight x)*‖a y‖ :=
        norm_integral_le_of_norm_le (hi.norm.const_mul _) (Eventually.of_forall hb)
      _ = (A*J)*poissonWeight x := by rw [integral_const_mul]; dsimp [J]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hw

private lemma heightKernel_differentiable {d : ℕ} {t : ℝ} (ht : 0 < t) :
    Differentiable ℝ (D d t) := by
  intro z
  have hz := heightDerivative_eq ht (d := d)
  rw [show D d t = _ from funext hz]
  exact (((hasFDerivAt_radialPower ht (-((d : ℝ)+1)/2) z).const_mul _).sub
    ((hasFDerivAt_radialPower ht (-((d : ℝ)+1)/2-1) z).const_mul _)).differentiableAt

private lemma reproducingKernel_fderiv_bound {d : ℕ} (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {s : ℝ}, 0 < s → ∀ z : Euclidean d,
      ‖fderiv ℝ (L d s) z‖ ≤ C / (2*s + ‖z‖)^(d+1) := by
  obtain ⟨C,hC,h⟩ := poissonKernelGradientBounds hd
  refine ⟨2*C, by positivity, ?_⟩
  intro s hs z
  let t := 2*s
  have ht : 0 < t := by dsimp [t]; positivity
  have hP := (P201.Elliptic.HalfSpaceLift.kernel_spatial_contDiff (m := d) ht).differentiable
    (by simp)
  have hD := heightKernel_differentiable (d := d) ht
  have hsum := h ht z
  have h1 : ‖t • fderiv ℝ (poissonKernel d t) z‖ ≤ C*t/(t+‖z‖)^(d+1) :=
    (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg ‖D d t z‖))).trans hsum.1
  rw [norm_smul, Real.norm_of_nonneg ht.le,
    show C*t/(t+‖z‖)^(d+1) = t*(C/(t+‖z‖)^(d+1)) by ring,
    mul_le_mul_iff_right₀ ht] at h1
  have h2 : ‖fderiv ℝ (D d t) z‖ ≤ C/(t+‖z‖)^(d+1) := by
    refine hsum.2.trans ?_
    rw [show d+2 = (d+1)+1 by omega, pow_succ]
    have hp : 0 < (t+‖z‖)^(d+1) := by positivity
    apply (div_le_div_iff₀ (by positivity) hp).2
    calc
      _ = (C*(t+‖z‖)^(d+1))*t := by ring
      _ ≤ (C*(t+‖z‖)^(d+1))*(t+‖z‖) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg z)) (mul_nonneg hC hp.le)
      _ = _ := by ring
  change ‖fderiv ℝ (P201Specs.Elliptic.HalfSpaceLift.poissonKernel d t - D d t) z‖ ≤ _
  rw [fderiv_sub (hP z) (hD z)]
  exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by dsimp [t]; ring))

set_option maxHeartbeats 500000 in
private lemma test_large_bound {d : ℕ} (hd : 1 ≤ d) {a : Euclidean d → ℂ}
    (ha : Continuous a) (hc : HasCompactSupport a) (hm : (∫ x, a x) = 0) :
    ∃ C S : ℝ, 0 ≤ C ∧ 1 ≤ S ∧ ∀ s : ℝ, S ≤ s → ∀ x,
      ‖convolution (L d s) a x‖ ≤ C / (s + ‖x‖) ^ (d+1) := by
  obtain ⟨B,M,hB,hM,haM,haB⟩ := compact_test_bound ha hc
  obtain ⟨C,hC,hgrad⟩ := reproducingKernel_fderiv_bound hd
  have hai := ha.integrable_of_hasCompactSupport (μ := volume) hc
  let J := ∫ y, ‖a y‖
  have hJ : 0 ≤ J := integral_nonneg fun _ => norm_nonneg _
  refine ⟨C*B*J, B, by positivity, hB, ?_⟩
  intro s hs x
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < 2*s := by positivity
  have hf : Differentiable ℝ (L d s) :=
    ((P201.Elliptic.HalfSpaceLift.kernel_spatial_contDiff (m := d) ht0).differentiable
      (by simp)).sub (heightKernel_differentiable ht0)
  let A := C/(s+‖x‖)^(d+1)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hgrad' : ∀ z ∈ closedBall x B, ‖fderiv ℝ (L d s) z‖ ≤ A := by
    intro z hz
    have hz' : ‖z-x‖ ≤ B := by simpa [dist_eq_norm] using hz
    refine (hgrad hs0 z).trans ?_
    exact div_le_div_of_nonneg_left hC (by positivity) (pow_le_pow_left₀ (by positivity)
      (by linarith [norm_sub_bound x z, norm_sub_rev x z]) _)
  have hmv : ∀ y : Euclidean d, ‖y‖ ≤ B → ‖L d s (x-y) - L d s x‖ ≤ A*B := by
    intro y hy
    have hx : x ∈ closedBall x B := mem_closedBall_self (by linarith)
    have hxy : x-y ∈ closedBall x B := by simpa [dist_eq_norm] using hy
    refine ((convex_closedBall x B).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hf z) hgrad' hx hxy).trans ?_
    simpa using mul_le_mul_of_nonneg_left hy hA
  have hi : Integrable (fun y => L d s (x-y) • a y) volume :=
    (((reproducingKernel_continuous hs0).comp (continuous_const.sub continuous_id)).smul
      ha).integrable_of_hasCompactSupport hc.smul_left
  have hj : Integrable (fun y => L d s x • a y) volume := by
    have hh := hai.smul (L d s x)
    exact hh
  have hzero : (∫ y, L d s x • a y) = 0 := by rw [integral_smul, hm, smul_zero]
  have heq : convolution (L d s) a x = ∫ y, (L d s (x-y) - L d s x) • a y := by
    simp_rw [sub_smul]
    rw [integral_sub hi hj, hzero, sub_zero, convolution_fixed]
  rw [heq]
  calc
    _ ≤ ∫ y, (A*B)*‖a y‖ := by
      refine norm_integral_le_of_norm_le (hai.norm.const_mul _) (Eventually.of_forall fun y => ?_)
      by_cases hy : B < ‖y‖
      · simp [haB y hy]
      · rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hmv y (le_of_not_gt hy)) (norm_nonneg _)
    _ = _ := by rw [integral_const_mul]; dsimp [A,J]; ring

theorem poissonReproducingTestBounds :
    Specs.FourierAN06.Hardy.poissonReproducingTestBoundsStatement := by
  intro d hd a ha hc hm
  exact ⟨test_pointwise_limit hd ha.continuous hc, test_small_bound hd ha.continuous hc,
    test_large_bound hd ha.continuous hc hm⟩

private lemma weight_nonneg {d : ℕ} (x : Euclidean d) : 0 ≤ poissonWeight x := by
  rw [weight_eq]
  positivity

private lemma weight_le_one {d : ℕ} (x : Euclidean d) : poissonWeight x ≤ 1 := by
  rw [weight_eq, inv_le_one₀ (by positivity)]
  exact one_le_pow₀ (by linarith [norm_nonneg x])

private lemma weight_continuous (d : ℕ) : Continuous (poissonWeight : Euclidean d → ℝ) := by
  have he : (poissonWeight : Euclidean d → ℝ) = fun x => ((1+‖x‖)^(d+1))⁻¹ :=
    funext weight_eq
  rw [he]
  exact ((continuous_const (y := (1 : ℝ))).add
    (continuous_norm (E := Euclidean d)) |>.pow (d+1)).inv₀
    (fun x => (pow_pos (add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg x)) (d+1)).ne')

private lemma weight_bound_of_distance {d : ℕ} {x y : Euclidean d} {K : ℝ}
    (h : 1+‖y‖ ≤ K*(1+‖x‖)) : poissonWeight x ≤ K^(d+1)*poissonWeight y := by
  rw [weight_eq, weight_eq, ← one_div, ← div_eq_mul_inv]
  exact (div_pow_le (n := d+1) zero_le_one (by positivity) (by positivity) h).trans_eq
    (by rw [one_mul])

private lemma weight_shift_bound {d : ℕ} (x y : Euclidean d) :
    poissonWeight (x-y) ≤ (1+‖x‖)^(d+1)*poissonWeight y := by
  apply weight_bound_of_distance
  have h := norm_sub_bound y x
  rw [norm_sub_rev y x] at h
  nlinarith [mul_nonneg (norm_nonneg x) (norm_nonneg (x-y))]

private lemma weight_product_bound {d : ℕ} (x y : Euclidean d) :
    poissonWeight (x-y) * poissonWeight x ≤
      (2 : ℝ)^(d+1)*poissonWeight y*(poissonWeight (x-y)+poissonWeight x) := by
  have htri := norm_sub_bound y x
  rw [norm_sub_rev y x] at htri
  rcases le_total ‖x-y‖ ‖x‖ with h | h
  · have hw := weight_bound_of_distance (x := x) (y := y) (K := 2) (by linarith)
    calc
      _ ≤ poissonWeight (x-y)* (2^(d+1)*poissonWeight y) :=
        mul_le_mul_of_nonneg_left hw (weight_nonneg _)
      _ = (2 : ℝ)^(d+1)*poissonWeight y*poissonWeight (x-y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (weight_nonneg _))
        (mul_nonneg (by positivity) (weight_nonneg _))
  · have hw := weight_bound_of_distance (x := x-y) (y := y) (K := 2) (by linarith)
    calc
      _ ≤ (2 : ℝ)^(d+1)*poissonWeight y*poissonWeight x :=
        mul_le_mul_of_nonneg_right hw (weight_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (weight_nonneg _))
        (mul_nonneg (by positivity) (weight_nonneg _))

private lemma weighted_product_integrable {d : ℕ} {b : Euclidean d → ℂ}
    (hb : PoissonWeightedIntegrable b) :
    Integrable (fun p : Euclidean d × Euclidean d =>
      poissonWeight (p.1-p.2)*‖b p.2‖*poissonWeight p.1) (volume.prod volume) := by
  let f := fun p : Euclidean d × Euclidean d =>
    poissonWeight (p.2-p.1)*‖b p.1‖*poissonWeight p.2
  have hm : AEStronglyMeasurable f (volume.prod volume) :=
    (((weight_continuous d).comp (continuous_snd.sub continuous_fst)).aestronglyMeasurable.mul
      hb.1.aestronglyMeasurable.norm.comp_fst).mul
      ((weight_continuous d).comp continuous_snd).aestronglyMeasurable
  have hi : Integrable f (volume.prod volume) := by
    apply (integrable_prod_iff hm).2
    have hbound (y : Euclidean d) : Integrable (fun x =>
        (2 : ℝ)^(d+1)*(‖b y‖*poissonWeight y) *
          (poissonWeight (x-y)+poissonWeight x)) volume :=
      (((weight_integrable d).comp_sub_right y).add (weight_integrable d)).const_mul _
    have hle (y x : Euclidean d) : ‖f (y,x)‖ ≤
        (2 : ℝ)^(d+1)*(‖b y‖*poissonWeight y) *
          (poissonWeight (x-y)+poissonWeight x) := by
      dsimp [f]
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg (weight_nonneg _) (norm_nonneg _))
        (weight_nonneg _))]
      calc
        _ = ‖b y‖*(poissonWeight (x-y)*poissonWeight x) := by ring
        _ ≤ ‖b y‖* (2^(d+1)*poissonWeight y*(poissonWeight (x-y)+poissonWeight x)) :=
          mul_le_mul_of_nonneg_left (weight_product_bound x y) (norm_nonneg _)
        _ = _ := by ring
    have hfm (y : Euclidean d) : Continuous (fun x => f (y,x)) := by
      have hshift : Continuous (fun x : Euclidean d => x-y) := continuous_id.sub continuous_const
      change Continuous (fun x => poissonWeight (x-y) * ‖b y‖ * poissonWeight x)
      exact (((weight_continuous d).comp hshift).mul
        (continuous_const (y := ‖b y‖))).mul (weight_continuous d)
    refine ⟨Eventually.of_forall fun y => (hbound y).mono' (hfm y).aestronglyMeasurable
      (Eventually.of_forall (hle y)), ?_⟩
    refine (hb.2.const_mul ((2 : ℝ)^(d+1)*(2*∫ z : Euclidean d, poissonWeight z))).mono'
      hm.norm.integral_prod_right' (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    calc
      _ ≤ ∫ x, (2 : ℝ)^(d+1)*(‖b y‖*poissonWeight y) *
          (poissonWeight (x-y)+poissonWeight x) :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (hbound y)
          (Eventually.of_forall (hle y))
      _ = _ := by
        rw [integral_const_mul, integral_add ((weight_integrable d).comp_sub_right y)
          (weight_integrable d), integral_sub_right_eq_self]
        ring
  exact hi.swap

private lemma compactTest_weighted {d : ℕ} {a : Euclidean d → ℂ}
    (ha : Continuous a) (hc : HasCompactSupport a) : PoissonWeightedIntegrable a := by
  have hi := ha.integrable_of_hasCompactSupport (μ := volume) hc
  refine ⟨hi.locallyIntegrable, hi.norm.mono'
    ((ha.norm.mul (weight_continuous d)).aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)⟩
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (weight_nonneg _))]
  exact mul_le_of_le_one_right (norm_nonneg _) (weight_le_one x)

private lemma heightKernel_even {d : ℕ} {t : ℝ} (ht : 0 < t) (z : Euclidean d) :
    D d t (-z) = D d t z := by
  simp only [heightDerivative_eq ht, radialPower, norm_neg, D]

private lemma heightKernel_continuousOn (d : ℕ) :
    ContinuousOn (fun p : ℝ × Euclidean d => D d p.1 p.2) (Ioi 0 ×ˢ univ) := by
  refine ContinuousOn.congr ?_ (fun p hp => heightDerivative_eq hp.1 p.2)
  have h : Continuous (fun p : ℝ × Euclidean d => p.1^2 + ‖p.2‖^2) :=
    (continuous_fst.pow 2).add (continuous_snd.norm.pow 2)
  have hp (q : ℝ) : ContinuousOn (fun p : ℝ × Euclidean d => radialPower p.1 q p.2)
      (Ioi 0 ×ˢ univ) := by
    apply h.continuousOn.rpow_const
    intro p hp
    left
    have hp' : 0 < p.1 := hp.1
    positivity
  exact ((continuous_const.mul continuous_fst).continuousOn.mul (hp _)).sub
    ((continuous_const.mul (continuous_fst.pow 3)).continuousOn.mul (hp _))

private lemma heightKernel_continuous {d : ℕ} {t : ℝ} (ht : 0 < t) : Continuous (D d t) :=
  ((P201.Elliptic.HalfSpaceLift.normalKernel_continuous d ht).const_mul t).congr
    (fun z => by change _ = t * deriv (fun s => poissonKernel d s z) t; rw [deriv_kernel_eq_normal ht])

private lemma heightKernel_window_bound {d : ℕ} (hd : 1 ≤ d) {ε R : ℝ}
    (hε : 0 < ε) (hεR : ε ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc ε R, ∀ z : Euclidean d, ‖D d t z‖ ≤ C*poissonWeight z := by
  obtain ⟨C,hC,h⟩ := poissonKernelCompactDomination hd hε hεR (R := 0) le_rfl
  refine ⟨R*C, mul_nonneg (hε.le.trans hεR) hC, ?_⟩
  intro t ht z
  have h0 := h (t := t) ht (x := 0) (by simp) (-z)
  have ht0 := hε.trans_le ht.1
  change ‖t * deriv (fun s => poissonKernel d s z) t‖ ≤ _
  rw [norm_mul, Real.norm_of_nonneg ht0.le]
  have hh : ‖deriv (fun s => poissonKernel d s z) t‖ ≤ C*poissonWeight z := by
    simpa only [zero_sub, neg_neg, weight_eq, norm_neg] using h0.2.2
  exact (mul_le_mul_of_nonneg_left hh ht0.le).trans
    (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ht.2 hC) (weight_nonneg _))

private def scaleWindow (ε R : ℝ) : Measure ℝ :=
  poissonScaleMeasure.restrict (Ioo ε R)

private lemma scaleWindow_density {ε R : ℝ} (hε : 0 < ε) :
    scaleWindow ε R = ((volume : Measure ℝ).restrict (Ioo ε R)).withDensity
      (fun t => ENNReal.ofReal t⁻¹) := by
  unfold scaleWindow poissonScaleMeasure Specs.FourierAN06.Hardy.poissonScaleMeasure
  rw [restrict_withDensity measurableSet_Ioo, Measure.restrict_restrict_of_subset]
  exact fun _ ht => hε.trans ht.1

private lemma scaleWindow_finite {ε R : ℝ} (hε : 0 < ε) :
    IsFiniteMeasure (scaleWindow ε R) := by
  rw [scaleWindow_density hε]
  have hle : ((volume : Measure ℝ).restrict (Ioo ε R)).withDensity
      (fun t => ENNReal.ofReal t⁻¹) ≤
        ((volume : Measure ℝ).restrict (Ioo ε R)).withDensity (fun _ => ENNReal.ofReal ε⁻¹) := by
    apply withDensity_mono
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := ε) (b := R))]
      with t ht
    exact ENNReal.ofReal_le_ofReal (inv_anti₀ hε ht.1.le)
  rw [withDensity_const] at hle
  refine ⟨(hle univ).trans_lt ?_⟩
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

private lemma scaleWindow_ae_mem {ε R : ℝ} : ∀ᵐ t ∂scaleWindow ε R, t ∈ Icc ε R :=
  (ae_restrict_mem measurableSet_Ioo).mono fun _ ht => Ioo_subset_Icc_self ht

private lemma window_aestronglyMeasurable {d : ℕ} {F : ℝ × Euclidean d → ℂ} {ε R : ℝ}
    (h : ContinuousOn F (Icc ε R ×ˢ (univ : Set (Euclidean d)))) :
    AEStronglyMeasurable F ((scaleWindow ε R).prod volume) := by
  unfold scaleWindow
  rw [Measure.restrict_prod_eq_prod_univ]
  exact (h.mono (prod_mono Ioo_subset_Icc_self Subset.rfl)).aestronglyMeasurable
    (measurableSet_Ioo.prod MeasurableSet.univ)

private lemma heightConvolution_continuousOn {d : ℕ} {b : Euclidean d → ℂ}
    (hb : PoissonWeightedIntegrable b) {ε R C : ℝ} (hε : 0 < ε) (hC : 0 ≤ C)
    (hD : ∀ t ∈ Icc ε R, ∀ z : Euclidean d, ‖D d t z‖ ≤ C*poissonWeight z) :
    ContinuousOn (fun q : ℝ × Euclidean d => convolution (D d q.1) b q.2)
      (Icc ε R ×ˢ univ) := by
  simp_rw [convolution_fixed]
  intro p hp
  have hmem : ∀ᶠ q : ℝ × Euclidean d in 𝓝[Icc ε R ×ˢ (univ : Set (Euclidean d))] p,
      q ∈ Icc ε R ×ˢ (univ : Set (Euclidean d)) := self_mem_nhdsWithin
  have hnorm : ∀ᶠ q : ℝ × Euclidean d in 𝓝[Icc ε R ×ˢ (univ : Set (Euclidean d))] p,
      ‖q.2‖ ≤ ‖p.2‖+1 := by
    have hp' : Tendsto (fun q : ℝ × Euclidean d => ‖q.2‖) (𝓝 p) (𝓝 ‖p.2‖) :=
      continuous_snd.norm.continuousAt.tendsto
    exact ((hp'.eventually_lt tendsto_const_nhds (show ‖p.2‖ < ‖p.2‖+1 by linarith)).mono
      (fun _ h => h.le)).filter_mono nhdsWithin_le_nhds
  let A := (1+(‖p.2‖+1))^(d+1)
  refine continuousWithinAt_of_dominated
    (bound := fun y => (C*A)*(‖b y‖*poissonWeight y)) ?_ ?_ (hb.2.const_mul _) ?_
  · filter_upwards [hmem] with q hq
    have hshift : Continuous (fun y : Euclidean d => q.2-y) :=
      continuous_const.sub continuous_id
    exact (((heightKernel_continuous (hε.trans_le hq.1.1)).comp hshift).aestronglyMeasurable).smul
      hb.1.aestronglyMeasurable
  · filter_upwards [hmem, hnorm] with q hq hn
    filter_upwards [] with y
    rw [norm_smul]
    have hw : poissonWeight (q.2-y) ≤ A*poissonWeight y :=
      (weight_shift_bound q.2 y).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by linarith) _) (weight_nonneg _))
    calc
      _ ≤ (C*poissonWeight (q.2-y))*‖b y‖ :=
        mul_le_mul_of_nonneg_right (hD q.1 hq.1 _) (norm_nonneg _)
      _ ≤ (C*(A*poissonWeight y))*‖b y‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hC) (norm_nonneg _)
      _ = _ := by ring
  · filter_upwards [] with y
    have hf : Continuous (fun q : ℝ × Euclidean d => (q.1,q.2-y)) :=
      continuous_fst.prodMk (continuous_snd.sub continuous_const)
    have hmaps : MapsTo (fun q : ℝ × Euclidean d => (q.1,q.2-y)) (Icc ε R ×ˢ univ)
        (Ioi 0 ×ˢ univ) := fun q hq => ⟨hε.trans_le hq.1.1, mem_univ _⟩
    exact (((heightKernel_continuousOn d).comp hf.continuousOn hmaps).smul
      continuousOn_const) p hp

private lemma compact_convolution_bound {d : ℕ} {a : Euclidean d → ℂ}
    (ha : Continuous a) (hc : HasCompactSupport a) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {k : Euclidean d → ℝ} {C : ℝ}, 0 ≤ C →
      (∀ z, ‖k z‖ ≤ C*poissonWeight z) → ∀ x,
      ‖convolution k a x‖ ≤ (C*A)*poissonWeight x := by
  obtain ⟨B,_,hB,_,_,haB⟩ := compact_test_bound ha hc
  let J := ∫ y, ‖a y‖
  have hJ : 0 ≤ J := integral_nonneg fun _ => norm_nonneg _
  let K : ℝ := (1+B)^(d+1)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨K*J, mul_nonneg hK hJ, ?_⟩
  intro k C hC hk x
  rw [convolution_fixed]
  have hai := (ha.integrable_of_hasCompactSupport (μ := volume) hc).norm
  calc
    _ ≤ ∫ y, (C*K*poissonWeight x)*‖a y‖ := by
      refine norm_integral_le_of_norm_le (hai.const_mul _) (Eventually.of_forall fun y => ?_)
      by_cases hy : B < ‖y‖
      · simp [haB y hy]
      · rw [norm_smul]
        have hw : poissonWeight (x-y) ≤ K*poissonWeight x := by
          have hbase : 1+‖x‖ ≤ (1+B)*(1+‖x-y‖) := by
            nlinarith [norm_sub_bound x y, le_of_not_gt hy,
              mul_nonneg (show 0 ≤ B by linarith) (norm_nonneg (x-y))]
          exact weight_bound_of_distance hbase
        exact mul_le_mul_of_nonneg_right
          ((hk (x-y)).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hw hC))
          (norm_nonneg _)
    _ = _ := by rw [integral_const_mul]; dsimp [J]; ring

private lemma endpoint_convolution_bound {d : ℕ} (hd : 1 ≤ d) {a : Euclidean d → ℂ}
    (ha : Continuous a) (hc : HasCompactSupport a) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖convolution (L d s) a x‖ ≤ C * poissonWeight x := by
  obtain ⟨A,hA,hconv⟩ := compact_convolution_bound ha hc
  obtain ⟨B,hB,hL⟩ := reproducingKernel_bound hd
  let K := (2*s)⁻¹+1
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨(B*(2*s)*K^(d+1))*A, by positivity, hconv (by positivity) ?_⟩
  intro z
  refine (hL hs z).trans ?_
  have hz : 1+‖z‖ ≤ K*(2*s+‖z‖) := by
    have he : (2*s)⁻¹*(2*s) = 1 := inv_mul_cancel₀ (by positivity)
    dsimp [K]
    nlinarith [mul_nonneg (inv_nonneg.mpr (show 0 ≤ 2*s by positivity)) (norm_nonneg z)]
  rw [weight_eq, ← div_eq_mul_inv]
  exact div_pow_le (by positivity) (by positivity) (by positivity) hz

private lemma integral_weight_product_bound {d : ℕ} (y : Euclidean d) :
    (∫ x, poissonWeight (x-y)*poissonWeight x) ≤
      ((2 : ℝ)^(d+1)*(2*∫ x : Euclidean d, poissonWeight x))*poissonWeight y := by
  have hw := weight_integrable d
  calc
    _ ≤ ∫ x, (2 : ℝ)^(d+1)*poissonWeight y*(poissonWeight (x-y)+poissonWeight x) :=
      integral_mono_of_nonneg (Eventually.of_forall fun x => mul_nonneg (weight_nonneg _)
        (weight_nonneg _)) (((hw.comp_sub_right y).add hw).const_mul _)
        (Eventually.of_forall fun x => weight_product_bound x y)
    _ = _ := by rw [integral_const_mul, integral_add (hw.comp_sub_right y) hw,
      integral_sub_right_eq_self]; ring

private def heightConvolution {d : ℕ} (a : Euclidean d → ℂ) (t : ℝ) (x : Euclidean d) : ℂ :=
  convolution (D d t) a x

private lemma doubleConvolution_bound {d : ℕ} {a : Euclidean d → ℂ} {t : ℝ}
    {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hD : ∀ z : Euclidean d, ‖D d t z‖ ≤ C*poissonWeight z)
    (hG : ∀ z, ‖heightConvolution a t z‖ ≤ B*poissonWeight z) (y : Euclidean d) :
    ‖heightConvolution (heightConvolution a t) t y‖ ≤
      (C*B*((2 : ℝ)^(d+1)*(2*∫ x : Euclidean d, poissonWeight x)))*poissonWeight y := by
  unfold heightConvolution at ⊢
  rw [convolution_fixed]
  have hi : Integrable (fun x => poissonWeight (x-y)*poissonWeight x) volume :=
    (weight_integrable d).mono'
      ((((weight_continuous d).comp (continuous_id.sub continuous_const)).mul
        (weight_continuous d)).aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (mul_nonneg (weight_nonneg _) (weight_nonneg _))]
        exact mul_le_of_le_one_left (weight_nonneg _) (weight_le_one _))
  calc
    _ ≤ ∫ x, (C*B)*(poissonWeight (x-y)*poissonWeight x) := by
      refine norm_integral_le_of_norm_le (hi.const_mul _) (Eventually.of_forall fun x => ?_)
      rw [norm_smul]
      have he : poissonWeight (y-x) = poissonWeight (x-y) := by
        rw [weight_eq, weight_eq, norm_sub_rev]
      calc
        _ ≤ (C*poissonWeight (y-x))*(B*poissonWeight x) :=
          mul_le_mul (hD _) (hG _) (norm_nonneg _) (mul_nonneg hC (weight_nonneg _))
        _ = _ := by rw [he]; ring
    _ ≤ _ := by
      rw [integral_const_mul, mul_assoc (C*B)]
      exact mul_le_mul_of_nonneg_left (integral_weight_product_bound y) (mul_nonneg hC hB)

private lemma doubleConvolution_continuousOn {d : ℕ} {a : Euclidean d → ℂ}
    {ε R C B : ℝ} (hε : 0 < ε) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hD : ∀ t ∈ Icc ε R, ∀ z : Euclidean d, ‖D d t z‖ ≤ C*poissonWeight z)
    (hG : ∀ t ∈ Icc ε R, ∀ z, ‖heightConvolution a t z‖ ≤ B*poissonWeight z)
    (hGc : ContinuousOn (fun p : ℝ × Euclidean d => heightConvolution a p.1 p.2)
      (Icc ε R ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × Euclidean d => heightConvolution (heightConvolution a p.1) p.1 p.2)
      (Icc ε R ×ˢ univ) := by
  change ContinuousOn (fun p : ℝ × Euclidean d =>
    ∫ z, D d p.1 z • heightConvolution a p.1 (p.2-z)) (Icc ε R ×ˢ univ)
  have hg (p : ℝ × Euclidean d) (hp : p ∈ Icc ε R ×ˢ (univ : Set (Euclidean d))) :
      Continuous (fun z => heightConvolution a p.1 (p.2-z)) :=
    continuousOn_univ.mp (hGc.comp (continuous_const.prodMk
      (continuous_const.sub continuous_id)).continuousOn
      (fun z _ => ⟨hp.1, mem_univ _⟩))
  refine continuousOn_of_dominated
    (bound := fun z => (C*B)*poissonWeight z) ?_ ?_ ((weight_integrable d).const_mul _) ?_
  · intro p hp
    exact (((heightKernel_continuous (hε.trans_le hp.1.1)).smul
      (hg p hp)).aestronglyMeasurable)
  · intro p hp
    filter_upwards [] with z
    rw [norm_smul]
    have hbnd : ‖heightConvolution a p.1 (p.2-z)‖ ≤ B :=
      (hG _ hp.1 _).trans (mul_le_of_le_one_right hB (weight_le_one _))
    exact (mul_le_mul (hD _ hp.1 _) hbnd (norm_nonneg _)
      (mul_nonneg hC (weight_nonneg _))).trans_eq (by ring)
  · filter_upwards [] with z
    have hD' := (heightKernel_continuousOn d).comp
      (continuous_fst.prodMk (continuous_const (y := z))).continuousOn
      (show MapsTo (fun p : ℝ × Euclidean d => (p.1,z)) (Icc ε R ×ˢ univ)
        (Ioi 0 ×ˢ univ) from fun p hp => ⟨hε.trans_le hp.1.1, mem_univ _⟩)
    exact hD'.smul (hGc.comp (continuous_fst.prodMk
      (continuous_snd.sub (continuous_const (y := z)))).continuousOn
      (fun p hp => ⟨hp.1, mem_univ _⟩))

private lemma convolution_as_complex {d : ℕ} (k : Euclidean d → ℝ) (f : Euclidean d → ℂ) :
    convolution k f = MeasureTheory.convolution (fun z => (k z : ℂ)) f
      (ContinuousLinearMap.mul ℂ ℂ) volume := by
  funext x
  change (∫ z, k z • f (x-z)) = ∫ z, (k z : ℂ) * f (x-z)
  simp_rw [Complex.real_smul]

private lemma integrable_kernel_convolution {d : ℕ} {k : Euclidean d → ℝ} {f : Euclidean d → ℂ}
    (hk : Integrable k volume) (hf : Integrable f volume) :
    Integrable (convolution k f) volume := by
  rw [convolution_as_complex]
  exact hk.ofReal.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hf

private lemma fourier_kernel_convolution {d : ℕ} {k : Euclidean d → ℝ} {f : Euclidean d → ℂ}
    (hk : Integrable k volume) (hf : Integrable f volume) (ξ : Euclidean d) :
    P201Specs.fourierIntegral (convolution k f) ξ =
      P201Specs.fourierIntegral (fun z => (k z : ℂ)) ξ * P201Specs.fourierIntegral f ξ := by
  rw [convolution_as_complex]
  rw [P201.fourierNormalization _ ξ, P201.fourierNormalization _ ξ,
    P201.fourierNormalization _ ξ]
  exact Real.fourier_mul_convolution_eq hk.ofReal hf ξ

private lemma continuous_kernel_convolution {d : ℕ} {k : Euclidean d → ℝ} {a : Euclidean d → ℂ}
    (hk : Integrable k volume) (ha : Continuous a) (hc : HasCompactSupport a) :
    Continuous (convolution k a) := by
  rw [convolution_as_complex]
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuous ha
  have hb : BddAbove (range fun x => ‖a x‖) := ⟨M, fun _ ⟨x,hx⟩ => hx ▸ hM x⟩
  exact hb.continuous_convolution_right_of_integrable (ContinuousLinearMap.mul ℂ ℂ)
    hk.ofReal ha

private lemma endpoint_pairing_integrable {d : ℕ} (hd : 1 ≤ d) {a b : Euclidean d → ℂ}
    (ha : Continuous a) (hc : HasCompactSupport a) (hb : PoissonWeightedIntegrable b)
    {s : ℝ} (hs : 0 < s) :
    Integrable (fun x => b x * star (convolution (L d s) a x)) volume := by
  obtain ⟨C,hC,hbound⟩ := endpoint_convolution_bound hd ha hc hs
  have hf := continuous_kernel_convolution (poissonReproducingKernelFourier hd hs).1 ha hc
  refine (hb.2.const_mul C).mono'
    (hb.1.aestronglyMeasurable.mul hf.aestronglyMeasurable.star)
    (Eventually.of_forall fun x => ?_)
  rw [norm_mul, norm_star]
  exact (mul_le_mul_of_nonneg_left (hbound x) (norm_nonneg _)).trans_eq (by ring)

private def windowDerivativeSymbol (k t : ℝ) : ℝ := -k*t*Real.exp (-k*t)
private def windowEndpointSymbol (k t : ℝ) : ℝ := (1+2*k*t)*Real.exp (-2*k*t)

private lemma window_symbol_integral {ε R : ℝ} (hε : 0 < ε) (hεR : ε < R) (k : ℝ) :
    (∫ t, (windowDerivativeSymbol k t)^2 ∂scaleWindow ε R) =
      (windowEndpointSymbol k ε - windowEndpointSymbol k R)/4 := by
  let g : ℝ → ℝ := fun t => k^2*t*Real.exp (-2*k*t)
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hder (t : ℝ) : HasDerivAt (windowEndpointSymbol k) (-4*g t) t := by
    have h1 : HasDerivAt (fun t : ℝ => 1 + 2*k*t) (2*k) t := by
      simpa using ((hasDerivAt_id t).const_mul (2*k)).const_add 1
    have h2 : HasDerivAt (fun t : ℝ => -2*k*t) (-2*k) t := by
      simpa using (hasDerivAt_id t).const_mul (-2*k)
    have hh : HasDerivAt (windowEndpointSymbol k)
        ((2*k)*Real.exp (-2*k*t) +
          (1 + 2*k*t)*(Real.exp (-2*k*t)*(-2*k))) t := h1.mul h2.exp
    convert hh using 1
    dsimp [g]
    ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := ε) (b := R) (fun t _ => hder t)
    ((continuous_const.mul hg).intervalIntegrable (μ := volume) ε R)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hεR.le] at hFTC
  rw [scaleWindow_density hε, integral_withDensity_eq_integral_toReal_smul]
  · have heq : (∫ t in Ioo ε R,
        (ENNReal.ofReal t⁻¹).toReal • (windowDerivativeSymbol k t)^2) =
        ∫ t in Ioc ε R, g t := by
      rw [← restrict_Ioo_eq_restrict_Ioc]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      have ht0 : 0 < t := hε.trans ht.1
      change (ENNReal.ofReal t⁻¹).toReal • (windowDerivativeSymbol k t)^2 = g t
      rw [ENNReal.toReal_ofReal (inv_nonneg.mpr ht0.le), smul_eq_mul, windowDerivativeSymbol,
        mul_pow, pow_two (Real.exp _), ← Real.exp_add]
      rw [show -k*t + -k*t = -2*k*t by ring]
      dsimp [g]
      field_simp
    linarith [heq]
  · exact (measurable_id.inv).ennreal_ofReal
  · exact Eventually.of_forall fun _ => ENNReal.ofReal_lt_top

private lemma fourier_height_symbol {d : ℕ} (hd : 1 ≤ d) {t : ℝ} (ht : 0 < t)
    (ξ : Euclidean d) :
    P201Specs.fourierIntegral (fun z => (D d t z : ℂ)) ξ =
      (windowDerivativeSymbol (2*Real.pi*‖ξ‖) t : ℂ) := by
  rw [windowDerivativeSymbol, Complex.ofReal_mul]
  have he : -(2*Real.pi*‖ξ‖)*t = -2*Real.pi*t*‖ξ‖ := by ring
  rw [he]
  exact (poissonDerivativeMultipliers hd ht).2.2 ξ

private lemma fourier_endpoint_symbol {d : ℕ} (hd : 1 ≤ d) {t : ℝ} (ht : 0 < t)
    (ξ : Euclidean d) :
    P201Specs.fourierIntegral (fun z => (L d t z : ℂ)) ξ =
      (windowEndpointSymbol (2*Real.pi*‖ξ‖) t : ℂ) := by
  rw [windowEndpointSymbol, Complex.ofReal_mul,
    show 1+2*(2*Real.pi*‖ξ‖)*t = 1+4*Real.pi*t*‖ξ‖ by ring,
    show -2*(2*Real.pi*‖ξ‖)*t = -4*Real.pi*t*‖ξ‖ by ring]
  exact (poissonReproducingKernelFourier hd ht).2.2 ξ

private lemma fourier_doubleConvolution {d : ℕ} (hd : 1 ≤ d) {a : Euclidean d → ℂ}
    (ha : Integrable a volume) {t : ℝ} (ht : 0 < t) (ξ : Euclidean d) :
    P201Specs.fourierIntegral (heightConvolution (heightConvolution a t) t) ξ =
      ((windowDerivativeSymbol (2*Real.pi*‖ξ‖) t)^2 : ℝ) * P201Specs.fourierIntegral a ξ := by
  have hDi := (poissonDerivativeMultipliers hd ht).2.1
  have hAi := integrable_kernel_convolution hDi ha
  change P201Specs.fourierIntegral (convolution (D d t) (convolution (D d t) a)) ξ = _
  rw [fourier_kernel_convolution hDi hAi, fourier_kernel_convolution hDi ha,
    fourier_height_symbol hd ht, Complex.ofReal_pow, pow_two, mul_assoc]
  ring

private lemma window_convolution_eq {d : ℕ} (hd : 1 ≤ d) {a : Euclidean d → ℂ}
    (ha : Continuous a) (hc : HasCompactSupport a) {ε R B : ℝ} (hε : 0 < ε) (hεR : ε < R)
    (hB : 0 ≤ B)
    (hU : ∀ t ∈ Icc ε R, ∀ x, ‖heightConvolution (heightConvolution a t) t x‖ ≤
      B*poissonWeight x)
    (hUc : ContinuousOn (fun p : ℝ × Euclidean d => heightConvolution (heightConvolution a p.1)
      p.1 p.2) (Icc ε R ×ˢ univ)) :
    (fun x => 4 * ∫ t, heightConvolution (heightConvolution a t) t x ∂scaleWindow ε R) =
      fun x => convolution (L d ε) a x - convolution (L d R) a x := by
  let μ := scaleWindow ε R
  let U : ℝ × Euclidean d → ℂ := fun p =>
    heightConvolution (heightConvolution a p.1) p.1 p.2
  let F : Euclidean d → ℂ := fun x => 4 * ∫ t, U (t,x) ∂μ
  let Q : Euclidean d → ℂ := fun x => convolution (L d ε) a x - convolution (L d R) a x
  let : IsFiniteMeasure μ := scaleWindow_finite hε
  have hae : ∀ᵐ t ∂μ, t ∈ Icc ε R := scaleWindow_ae_mem
  have hUae : AEStronglyMeasurable U (μ.prod volume) := window_aestronglyMeasurable hUc
  have hUi : Integrable U (μ.prod volume) := by
    refine (((weight_integrable d).const_mul B).comp_snd μ).mono' hUae ?_
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ) (ν := volume)).ae hae] with p hp
    exact hU _ hp _
  have hFc : Continuous F := by
    apply Continuous.const_mul ?_ (4 : ℂ)
    refine continuous_of_dominated (bound := fun _ => B) ?_ ?_ (integrable_const _) ?_
    · intro x
      exact ((hUc.comp (continuous_id.prodMk (continuous_const (y := x))).continuousOn
        (show MapsTo (fun t => (t,x)) (Icc ε R) (Icc ε R ×ˢ univ) from
          fun t ht => ⟨ht, mem_univ _⟩)).mono Ioo_subset_Icc_self).aestronglyMeasurable
          measurableSet_Ioo
    · intro x
      filter_upwards [hae] with t ht
      exact (hU t ht x).trans (mul_le_of_le_one_right hB (weight_le_one _))
    · filter_upwards [hae] with t ht
      exact continuousOn_univ.mp (hUc.comp
        ((continuous_const (y := t)).prodMk continuous_id).continuousOn
        (fun x _ => ⟨ht, mem_univ _⟩))
  have hFi : Integrable F volume := hUi.integral_prod_right.const_mul _
  have hai := ha.integrable_of_hasCompactSupport (μ := volume) hc
  have hεi := (poissonReproducingKernelFourier hd hε).1
  have hRi := (poissonReproducingKernelFourier hd (hε.trans hεR)).1
  have hQci := integrable_kernel_convolution hεi hai
  have hQRi := integrable_kernel_convolution hRi hai
  change F = Q
  apply P201.Elliptic.HalfSpaceLift.continuous_integrable_fourier_injective hFi
    (hQci.sub hQRi) hFc ((continuous_kernel_convolution hεi ha hc).sub
      (continuous_kernel_convolution hRi ha hc))
  funext ξ
  change 𝓕 F ξ = 𝓕 Q ξ
  rw [← P201.fourierNormalization F ξ, ← P201.fourierNormalization Q ξ]
  have hphase : Integrable (fun p : ℝ × Euclidean d => P201Specs.fourierPhase p.2 ξ * U p)
      (μ.prod volume) := by
    have hpc : Continuous (fun p : ℝ × Euclidean d => P201Specs.fourierPhase p.2 ξ) := by
      dsimp [P201Specs.fourierPhase]
      fun_prop
    refine hUi.norm.mono' (hpc.aestronglyMeasurable.mul hUae) (Eventually.of_forall fun p => ?_)
    rw [norm_mul, P201.Elliptic.HalfSpaceLift.phase_norm, one_mul]
  have hF : P201Specs.fourierIntegral F ξ =
      4 * ∫ t, P201Specs.fourierIntegral (fun x => U (t,x)) ξ ∂μ := by
    change (∫ x, P201Specs.fourierPhase x ξ * (4 * ∫ t, U (t,x) ∂μ)) =
      4 * ∫ t, ∫ x, P201Specs.fourierPhase x ξ * U (t,x) ∂volume ∂μ
    have he (x : Euclidean d) :
        P201Specs.fourierPhase x ξ * (4 * ∫ t, U (t,x) ∂μ) =
          4 * ∫ t, P201Specs.fourierPhase x ξ * U (t,x) ∂μ := by
      rw [integral_const_mul]
      ring
    simp_rw [he]
    have hswap : Integrable (Function.uncurry (fun (x : Euclidean d) (t : ℝ) =>
        P201Specs.fourierPhase x ξ * U (t,x))) (volume.prod μ) := hphase.swap
    rw [integral_const_mul, integral_integral_swap hswap]
  have hQ : P201Specs.fourierIntegral Q ξ =
      P201Specs.fourierIntegral (convolution (L d ε) a) ξ -
      P201Specs.fourierIntegral (convolution (L d R) a) ξ := by
    change (∫ x, P201Specs.fourierPhase x ξ *
      (convolution (L d ε) a x - convolution (L d R) a x)) = _
    simp_rw [mul_sub]
    exact integral_sub (P201.Elliptic.HalfSpaceLift.phase_integrable hQci ξ)
      (P201.Elliptic.HalfSpaceLift.phase_integrable hQRi ξ)
  let k := 2*Real.pi*‖ξ‖
  have hUfourier : (∫ t, P201Specs.fourierIntegral (fun x => U (t,x)) ξ ∂μ) =
      ∫ t, ((windowDerivativeSymbol k t)^2 : ℝ) * P201Specs.fourierIntegral a ξ ∂μ := by
    apply integral_congr_ae
    filter_upwards [hae] with t ht
    exact fourier_doubleConvolution hd hai (hε.trans_le ht.1) ξ
  rw [hF, hQ, hUfourier, integral_mul_const, integral_complex_ofReal
    (f := fun t => (windowDerivativeSymbol k t)^2), window_symbol_integral hε hεR k,
    fourier_kernel_convolution hεi hai, fourier_kernel_convolution hRi hai,
    fourier_endpoint_symbol hd hε ξ, fourier_endpoint_symbol hd (hε.trans hεR) ξ]
  push_cast
  change 4 * (((windowEndpointSymbol k ε : ℂ) - (windowEndpointSymbol k R : ℂ))/4 *
    P201Specs.fourierIntegral a ξ) = _
  ring

private lemma integral_star_complex {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : X → ℂ) : (∫ x, star (f x) ∂μ) = star (∫ x, f x ∂μ) :=
  integral_conj

private lemma heightConvolution_adjoint {d : ℕ} {a b : Euclidean d → ℂ}
    (hb : PoissonWeightedIntegrable b) {t C B : ℝ} (ht : 0 < t) (hC : 0 ≤ C)
    (hD : ∀ z : Euclidean d, ‖D d t z‖ ≤ C*poissonWeight z)
    (hG : ∀ z, ‖heightConvolution a t z‖ ≤ B*poissonWeight z)
    (hGc : Continuous (heightConvolution a t)) :
    poissonBoundaryPairing (heightConvolution b t) (heightConvolution a t) =
      poissonBoundaryPairing b (heightConvolution (heightConvolution a t) t) := by
  let F : Euclidean d × Euclidean d → ℂ := fun p =>
    (D d t (p.1-p.2) • b p.2) * star (heightConvolution a t p.1)
  have hFc : AEStronglyMeasurable F (volume.prod volume) :=
    ((((heightKernel_continuous ht).comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable.smul
      hb.1.aestronglyMeasurable.comp_snd).mul
      (hGc.comp continuous_fst).aestronglyMeasurable.star)
  have hFi : Integrable F (volume.prod volume) := by
    refine ((weighted_product_integrable hb).const_mul (C*B)).mono' hFc
      (Eventually.of_forall fun p => ?_)
    change ‖((D d t (p.1-p.2) : ℂ)*b p.2)*star (heightConvolution a t p.1)‖ ≤ _
    rw [norm_mul, norm_mul, Complex.norm_real, norm_star]
    calc
      _ ≤ ((C*poissonWeight (p.1-p.2))*‖b p.2‖)*(B*poissonWeight p.1) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (hD _) (norm_nonneg _)) (hG _)
          (norm_nonneg _) (mul_nonneg (mul_nonneg hC (weight_nonneg _)) (norm_nonneg _))
      _ = _ := by ring
  change (∫ x, heightConvolution b t x * star (heightConvolution a t x)) =
    ∫ y, b y * star (heightConvolution (heightConvolution a t) t y)
  calc
    _ = ∫ x, ∫ y, F (x,y) := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [heightConvolution, convolution_fixed, ← integral_mul_const]
    _ = ∫ y, ∫ x, F (x,y) := integral_integral_swap hFi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with y
      rw [heightConvolution, convolution_fixed, ← integral_star_complex, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with x
      dsimp [F]
      have he : D d t (x-y) = D d t (y-x) := by
        rw [← neg_sub x y, heightKernel_even ht]
      rw [he]
      simp
      ring

private lemma window_product_integrable {d : ℕ} {b a : Euclidean d → ℂ}
    (hb : PoissonWeightedIntegrable b) {ε R C B : ℝ} (hε : 0 < ε) (hC : 0 ≤ C)
    (hD : ∀ t ∈ Icc ε R, ∀ z : Euclidean d, ‖D d t z‖ ≤ C*poissonWeight z)
    (hG : ∀ t ∈ Icc ε R, ∀ x, ‖heightConvolution a t x‖ ≤ B*poissonWeight x)
    (hGc : ContinuousOn (fun p : ℝ × Euclidean d => heightConvolution a p.1 p.2)
      (Icc ε R ×ˢ univ)) :
    Integrable (fun p : ℝ × Euclidean d =>
      heightConvolution b p.1 p.2 * star (heightConvolution a p.1 p.2))
      ((scaleWindow ε R).prod volume) := by
  let μ := scaleWindow ε R
  let : IsFiniteMeasure μ := scaleWindow_finite hε
  let E : Euclidean d → ℝ := fun x => ∫ y, poissonWeight (x-y)*‖b y‖*poissonWeight x
  have hE : Integrable E volume := (weighted_product_integrable hb).integral_prod_left
  have hF := heightConvolution_continuousOn hb hε hC hD
  have hae : ∀ᵐ t ∂μ, t ∈ Icc ε R := scaleWindow_ae_mem
  refine ((hE.const_mul (C*B)).comp_snd μ).mono'
    (window_aestronglyMeasurable (hF.mul hGc.star)) ?_
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ) (ν := volume)).ae hae]
    with p hp
  let t := p.1
  let x := p.2
  change ‖heightConvolution b t x * star (heightConvolution a t x)‖ ≤ (C*B)*E x
  rw [heightConvolution, convolution_fixed, ← integral_mul_const]
  have henv : Integrable (fun y => (C*B)*(poissonWeight (x-y)*‖b y‖*poissonWeight x))
      volume := by
    have hf : Integrable (fun y => poissonWeight (x-y)*‖b y‖) volume := by
      refine (hb.2.const_mul ((1+‖x‖)^(d+1))).mono'
        (((weight_continuous d).comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
          hb.1.aestronglyMeasurable.norm) (Eventually.of_forall fun y => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (weight_nonneg _) (norm_nonneg _))]
      exact (mul_le_mul_of_nonneg_right (weight_shift_bound x y) (norm_nonneg _)).trans_eq
        (by ring)
    exact (hf.mul_const _).const_mul _
  rw [show (C*B)*E x = ∫ y, (C*B)*(poissonWeight (x-y)*‖b y‖*poissonWeight x) by
    rw [integral_const_mul]]
  apply norm_integral_le_of_norm_le henv
  filter_upwards [] with y
  rw [norm_mul, norm_smul, norm_star]
  calc
    _ ≤ (C*poissonWeight (x-y)*‖b y‖)*(B*poissonWeight x) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (hD t hp _) (norm_nonneg _))
        (hG t hp _) (norm_nonneg _)
        (mul_nonneg (mul_nonneg hC (weight_nonneg _)) (norm_nonneg _))
    _ = _ := by ring

theorem poissonFiniteWindowPairing :
    Specs.FourierAN06.Hardy.poissonFiniteWindowPairingStatement := by
  intro d hd b a hb ha hc _ ε R hε hεR
  have hR := hε.trans hεR
  let μ := scaleWindow ε R
  let : IsFiniteMeasure μ := scaleWindow_finite hε
  have hae : ∀ᵐ t ∂μ, t ∈ Icc ε R := scaleWindow_ae_mem
  obtain ⟨C,hC,hD⟩ := heightKernel_window_bound hd hε hεR.le
  obtain ⟨A,hA,hK⟩ := compact_convolution_bound ha.continuous hc
  let B := C*A
  have hB := mul_nonneg hC hA
  have hG (t : ℝ) (ht : t ∈ Icc ε R) (x : Euclidean d) :
      ‖heightConvolution a t x‖ ≤ B*poissonWeight x := hK hC (hD t ht) x
  have hGc := heightConvolution_continuousOn (compactTest_weighted ha.continuous hc) hε hC hD
  refine ⟨window_product_integrable hb hε hC hD hG hGc, ?_, ?_⟩
  · intro s hs
    simp only [mem_insert_iff, mem_singleton_iff] at hs
    obtain rfl | rfl := hs
    · exact endpoint_pairing_integrable hd ha.continuous hc hb hε
    · exact endpoint_pairing_integrable hd ha.continuous hc hb hR
  let U := fun (t : ℝ) (x : Euclidean d) => heightConvolution (heightConvolution a t) t x
  let B₂ := C*B*((2 : ℝ)^(d+1)*(2*∫ x : Euclidean d, poissonWeight x))
  have hB₂ : 0 ≤ B₂ := by
    dsimp [B₂]
    have hJ : 0 ≤ ∫ x : Euclidean d, poissonWeight x :=
      integral_nonneg fun _ => weight_nonneg _
    positivity
  have hU : ∀ t ∈ Icc ε R, ∀ x, ‖U t x‖ ≤ B₂*poissonWeight x := fun t ht x =>
    doubleConvolution_bound hC hB (hD t ht) (hG t ht) x
  have hUc : ContinuousOn (fun p : ℝ × Euclidean d => U p.1 p.2)
      (Icc ε R ×ˢ univ) := doubleConvolution_continuousOn hε hC hB hD hG hGc
  have hpoint := window_convolution_eq hd ha.continuous hc hε hεR hB₂ hU hUc
  have hF : Integrable (fun p : ℝ × Euclidean d => b p.2 * star (U p.1 p.2))
      (μ.prod volume) := by
    refine ((hb.2.const_mul B₂).comp_snd μ).mono'
      (hb.1.aestronglyMeasurable.comp_snd.mul (window_aestronglyMeasurable hUc).star) ?_
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ) (ν := volume)).ae hae]
      with p hp
    rw [norm_mul, norm_star]
    exact (mul_le_mul_of_nonneg_left (hU p.1 hp p.2) (norm_nonneg _)).trans_eq (by ring)
  change (4 : ℂ) * (∫ t, poissonBoundaryPairing (heightConvolution b t)
    (heightConvolution a t) ∂μ) = ∫ x, b x *
      star (convolution (L d ε) a x - convolution (L d R) a x)
  calc
    _ = 4 * ∫ t, ∫ x, b x * star (U t x) ∂volume ∂μ := by
      congr 1
      apply integral_congr_ae
      filter_upwards [hae] with t ht
      have hct : Continuous (heightConvolution a t) := continuousOn_univ.mp (hGc.comp
        (continuous_const.prodMk continuous_id).continuousOn
        (show MapsTo (fun x : Euclidean d => (t,x)) univ (Icc ε R ×ˢ univ) from
          fun x _ => ⟨ht, mem_univ _⟩))
      exact heightConvolution_adjoint hb (hε.trans_le ht.1) hC (hD t ht) (hG t ht) hct
    _ = 4 * ∫ x, ∫ t, b x * star (U t x) ∂μ := by
      rw [integral_integral_swap hF]
    _ = ∫ x, b x * star (4 * ∫ t, U t x ∂μ) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with x
      rw [integral_const_mul, integral_star_complex, star_mul, show star (4 : ℂ) = 4 by simp]
      ring
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [congrFun hpoint x]

private lemma endpoint_pairing_sub {d : ℕ} (hd : 1 ≤ d) {a b : Euclidean d → ℂ}
    (ha : Continuous a) (hc : HasCompactSupport a) (hb : PoissonWeightedIntegrable b)
    {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R) :
    poissonBoundaryPairing b (fun x => convolution (L d ε) a x - convolution (L d R) a x) =
      poissonBoundaryPairing b (convolution (L d ε) a) -
      poissonBoundaryPairing b (convolution (L d R) a) := by
  change (∫ x, b x * star (convolution (L d ε) a x - convolution (L d R) a x)) = _
  simp_rw [star_sub, mul_sub]
  exact integral_sub (endpoint_pairing_integrable hd ha hc hb hε)
    (endpoint_pairing_integrable hd ha hc hb hR)

theorem poissonImproperPairing : Specs.FourierAN06.Hardy.poissonImproperPairingStatement := by
  intro d hd b a hb ha hc hm
  let F : ℝ → ℂ := fun s => poissonBoundaryPairing b (convolution (L d s) a)
  obtain ⟨hl, ⟨C,hC,hs⟩, ⟨C',S,hC',hS,hlarge⟩⟩ :=
    poissonReproducingTestBounds hd ha hc hm
  have hsmall : Tendsto F (𝓝[>] 0) (𝓝 (poissonBoundaryPairing b a)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => C*(‖b x‖*poissonWeight x))
    · filter_upwards [self_mem_nhdsWithin] with s (hs0 : 0 < s)
      exact (endpoint_pairing_integrable hd ha.continuous hc hb hs0).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s ht
      filter_upwards [] with x
      rw [norm_mul, norm_star]
      exact (mul_le_mul_of_nonneg_left (hs s ht.1 ht.2.le x) (norm_nonneg _)).trans_eq (by ring)
    · exact hb.2.const_mul C
    · filter_upwards [] with x
      exact (hl x).star.const_mul (b x)
  have hbig : Tendsto F atTop (𝓝 0) := by
    rw [← integral_zero (α := Euclidean d) (G := ℂ) (μ := volume)]
    apply tendsto_integral_filter_of_dominated_convergence (fun x => C'*(‖b x‖*poissonWeight x))
    · filter_upwards [Ici_mem_atTop S] with s ht
      exact (endpoint_pairing_integrable hd ha.continuous hc hb (by
        exact zero_lt_one.trans_le (hS.trans ht))).aestronglyMeasurable
    · filter_upwards [Ici_mem_atTop S] with s ht
      filter_upwards [] with x
      rw [norm_mul, norm_star]
      have hw' : C'/(s+‖x‖)^(d+1) ≤ C'*poissonWeight x := by
        rw [weight_eq, ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_left hC' (by positivity)
          (pow_le_pow_left₀ (by positivity) (by linarith [hS.trans ht]) _)
      exact (mul_le_mul_of_nonneg_left ((hlarge s ht x).trans hw') (norm_nonneg _)).trans_eq
        (by ring)
    · exact hb.2.const_mul C'
    · filter_upwards [] with x
      have hlim : Tendsto (fun s => convolution (L d s) a x) atTop (𝓝 0) := by
        apply tendsto_zero_iff_norm_tendsto_zero.mpr
        have hlim' : Tendsto (fun s : ℝ => C'*s⁻¹) atTop (𝓝 0) := by
          simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul C'
        refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim'
        filter_upwards [Ici_mem_atTop S] with s ht
        have hs1 := hS.trans ht
        have hbase : s ≤ (s+‖x‖)^(d+1) := (le_add_of_nonneg_right (norm_nonneg x)).trans
          (le_self_pow₀ (by linarith [norm_nonneg x]) (by omega))
        rw [← div_eq_mul_inv]
        exact (hlarge s ht x).trans (div_le_div_of_nonneg_left hC'
          (zero_lt_one.trans_le hs1) hbase)
      simpa using hlim.star.const_mul (b x)
  have hdiff := (hsmall.comp tendsto_fst).sub (hbig.comp tendsto_snd)
  simp only [sub_zero] at hdiff
  apply hdiff.congr'
  have hleft := (tendsto_fst (g := (atTop : Filter ℝ))).eventually
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))
  have hright := (tendsto_snd (f := (𝓝[>] (0 : ℝ)))).eventually (Ioi_mem_atTop (1 : ℝ))
  filter_upwards [hleft, hright] with p hp hp'
  exact ((poissonFiniteWindowPairing hd hb ha hc hm hp.1 (hp.2.trans hp')).2.2.trans
    (endpoint_pairing_sub hd ha.continuous hc hb hp.1 (zero_lt_one.trans hp'))).symm

end FourierAN06.Hardy

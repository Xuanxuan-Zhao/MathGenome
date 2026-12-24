import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.RadialSubsequence
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CircleParseval
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Disk
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch06.SchwarzPick

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace YeChenExp

open Specs.YeChenExp.CircleParseval (trace coeff two_pi_pos)
open Specs.YeChenExp.RadialSubsequence

private def radialPoint (r t : ℝ) : ℂ :=
  (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)

private theorem norm_radialPoint {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    ‖radialPoint r t‖ = r := by
  simp [radialPoint, Complex.norm_exp_ofReal_mul_I, abs_of_nonneg hr]

private theorem radialPoint_mem {r : ℝ} (hr : 0 ≤ r) (h₁ : r < 1) (t : ℝ) :
    radialPoint r t ∈ unitDisk := by
  change radialPoint r t ∈ Metric.ball (0 : ℂ) 1
  simpa [Metric.mem_ball, norm_radialPoint hr] using h₁

private theorem holomorphicTrace_continuous {g : ℂ → ℂ}
    (hg : D12Complex.HolomorphicOn unitDisk g)
    {r : ℝ} (hr : 0 ≤ r) (h₁ : r < 1) : Continuous (trace g r) := by
  have hc : ContinuousOn g unitDisk := fun z hz ↦ (hg.2 z hz).continuousAt.continuousWithinAt
  exact hc.comp_continuous (f := radialPoint r) (by unfold radialPoint; fun_prop)
    (radialPoint_mem hr h₁)

private instance : IsFiniteMeasure angleMeasure := Real.isFiniteMeasure_restrict_Ioc _ _

private theorem continuous_memLp_angle {f : ℝ → ℂ} (hf : Continuous f) :
    MemLp f 2 angleMeasure := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) (2 * Real.pi)) hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable M
    ((ae_restrict_iff' measurableSet_Ioc).2
      (Eventually.of_forall fun t ht ↦ hM t (Ioc_subset_Icc_self ht)))

private theorem angularL2_eq {f : ℝ → ℂ} (hf : MemLp f 2 angleMeasure) :
    angularL2 f = hf.toLp f := by simp [angularL2, hf]

private theorem angularL2_ae {f : ℝ → ℂ} (hf : MemLp f 2 angleMeasure) :
    (angularL2 f : ℝ → ℂ) =ᵐ[angleMeasure] f := by
  rw [angularL2_eq hf]
  exact hf.coeFn_toLp

private theorem angularL2_sub {f g : ℝ → ℂ}
    (hf : MemLp f 2 angleMeasure) (hg : MemLp g 2 angleMeasure) :
    angularL2 (f - g) = angularL2 f - angularL2 g := by
  rw [angularL2_eq hf, angularL2_eq hg, angularL2_eq (hf.sub hg)]
  exact MemLp.toLp_sub hf hg

private theorem angularL2_norm_sq {f : ℝ → ℂ} (hf : MemLp f 2 angleMeasure) :
    ‖angularL2 f‖ ^ 2 = ∫ t in 0..2 * Real.pi, ‖f t‖ ^ 2 := by
  rw [intervalIntegral.integral_of_le two_pi_pos.le]
  change _ = ∫ t, ‖f t‖ ^ 2 ∂angleMeasure
  have he := congrArg Complex.re (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (angularL2 f))
  change RCLike.re (inner ℂ (angularL2 f) (angularL2 f)) = _ at he
  rw [L2.inner_def, ← integral_re (L2.integrable_inner (𝕜 := ℂ) _ _)] at he
  have hreal : ((‖angularL2 f‖ : ℂ) ^ 2).re = ‖angularL2 f‖ ^ 2 := by
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [← he.trans hreal]
  apply integral_congr_ae
  filter_upwards [angularL2_ae hf] with t ht
  rw [ht, inner_self_eq_norm_sq_to_K]
  change ((‖f t‖ : ℂ) ^ 2).re = _
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

private theorem hasSum_sq_angular {f : ℝ → ℂ} (hf : MemLp f 2 angleMeasure) :
    HasSum (fun k ↦ ‖fourierCoeffOn two_pi_pos f k‖ ^ 2)
      ((2 * Real.pi)⁻¹ * ‖angularL2 f‖ ^ 2) := by
  simpa [angularL2_norm_sq hf, smul_eq_mul] using hasSum_sq_fourierCoeffOn two_pi_pos hf

private theorem fourierCoeffOn_sub_continuous {f g : ℝ → ℂ} (hf : Continuous f)
    (hg : Continuous g) (k : ℤ) :
    fourierCoeffOn two_pi_pos (fun t ↦ f t - g t) k =
      fourierCoeffOn two_pi_pos f k - fourierCoeffOn two_pi_pos g k := by
  have hχ : Continuous (fun t : ℝ ↦
      fourier (-k) (t : AddCircle (2 * Real.pi - 0))) :=
    (fourier (-k)).continuous.comp (AddCircle.continuous_mk' (2 * Real.pi - 0))
  simp only [fourierCoeffOn_eq_integral, smul_sub]
  rw [intervalIntegral.integral_sub, smul_sub]
  · exact (hχ.smul hf).intervalIntegrable _ _
  · exact (hχ.smul hg).intervalIntegrable _ _

private theorem hasSum_nonnegative_modes {f : ℝ → ℂ} {a : ℕ → ℂ}
    (hf : MemLp f 2 angleMeasure)
    (h : ∀ k : ℤ, fourierCoeffOn two_pi_pos f k = if 0 ≤ k then a k.toNat else 0) :
    HasSum (fun n ↦ ‖a n‖ ^ 2) ((2 * Real.pi)⁻¹ * ‖angularL2 f‖ ^ 2) := by
  have hinj : Function.Injective (fun n : ℕ ↦ (n : ℤ)) := fun _ _ h ↦ Int.ofNat.inj h
  have hz (k : ℤ) (hk : k ∉ Set.range (fun n : ℕ ↦ (n : ℤ))) :
      ‖fourierCoeffOn two_pi_pos f k‖ ^ 2 = 0 := by
    have hk' : ¬0 ≤ k := fun hn ↦ hk ⟨k.toNat, Int.toNat_of_nonneg hn⟩
    simp [h, hk']
  simpa [Function.comp_def, h] using (hinj.hasSum_iff hz).mpr (hasSum_sq_angular hf)

private theorem eventually_good_radius :
    ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), r ∈ Ioo 0 1 := by
  exact (Ioo_mem_nhdsLT zero_lt_one)

private theorem square_summable_coeff {g : ℂ → ℂ} (hg : BoundedHolomorphic g) :
    Summable (fun n ↦ ‖coeff g n‖ ^ 2) := by
  obtain ⟨M, hM⟩ := hg.2
  refine summable_of_sum_range_le (c := M ^ 2) (fun _ ↦ sq_nonneg _) fun N ↦ ?_
  have ht : Tendsto (fun r : ℝ ↦ ∑ n ∈ Finset.range N, ‖coeff g n‖ ^ 2 * r ^ (2 * n))
      (𝓝[<] 1) (𝓝 (∑ n ∈ Finset.range N, ‖coeff g n‖ ^ 2)) := by
    have hc : Continuous fun r : ℝ ↦
        ∑ n ∈ Finset.range N, ‖coeff g n‖ ^ 2 * r ^ (2 * n) := by fun_prop
    have ht := (hc.continuousAt (x := (1 : ℝ))).continuousWithinAt (s := Iio 1)
    simpa [ContinuousWithinAt] using ht
  refine le_of_tendsto ht ?_
  filter_upwards [eventually_good_radius] with r hr
  have hp := circleParseval g hg.1 r hr.1.le hr.2
  refine (hp.summable.sum_le_tsum _ (fun n _ ↦ mul_nonneg (sq_nonneg _) (pow_nonneg hr.1.le _))).trans ?_
  rw [hp.tsum_eq]
  have hc := holomorphicTrace_continuous hg.1 hr.1.le hr.2
  have hint : ∫ t in 0..2 * Real.pi, ‖trace g r t‖ ^ 2 ≤ (2 * Real.pi) * M ^ 2 := by
    have hi := intervalIntegral.integral_mono_on (μ := volume) two_pi_pos.le
      ((hc.norm.pow 2).intervalIntegrable 0 (2 * Real.pi))
      ((continuous_const : Continuous (fun _ : ℝ ↦ M ^ 2)).intervalIntegrable _ _)
      (fun t _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hM _ (radialPoint_mem hr.1.le hr.2 t)) 2)
    simpa [intervalIntegral.integral_const, smul_eq_mul] using hi
  exact (mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr two_pi_pos.le)).trans_eq
    (by rw [← mul_assoc, inv_mul_cancel₀ two_pi_pos.ne', one_mul])

private theorem deriv_holomorphic {g : ℂ → ℂ} (hg : D12Complex.HolomorphicOn unitDisk g) :
    D12Complex.HolomorphicOn unitDisk (deriv g) := by
  refine ⟨hg.1, fun x hx ↦ ?_⟩
  have hd : DifferentiableOn ℂ g unitDisk := fun z hz ↦ (hg.2 z hz).differentiableWithinAt
  exact (hd.deriv hg.1 x hx).differentiableAt (hg.1.mem_nhds hx)

private theorem coeff_deriv (g : ℂ → ℂ) (n : ℕ) :
    coeff (deriv g) n = (n + 1 : ℂ) * coeff g (n + 1) := by
  rw [coeff, coeff, ← iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one]
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  field_simp

private theorem derivative_weight_le_one {r : ℝ} (hr : r ∈ Ioo 0 1) (n : ℕ) :
    (1 - r) * (n + 1 : ℝ) * r ^ n ≤ 1 := by
  have h (k : ℕ) (hk : k ∈ Finset.range (n + 1)) : r ^ n ≤ r ^ k :=
    pow_le_pow_of_le_one hr.1.le hr.2.le (by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hk))
  have hi := Finset.sum_le_sum h
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hi
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr hr.2.le)).trans ?_
  have he := geom_sum_mul r (n + 1)
  rw [show (1 - r) * (∑ i ∈ Finset.range (n + 1), r ^ i) =
    -((∑ i ∈ Finset.range (n + 1), r ^ i) * (r - 1)) by ring, he]
  linarith [pow_nonneg hr.1.le (n + 1)]

private theorem weightedDerivative_continuous {g : ℂ → ℂ}
    (hg : D12Complex.HolomorphicOn unitDisk g) {r : ℝ} (hr : r ∈ Ioo 0 1) :
    Continuous (weightedDerivative g r) :=
  continuous_const.mul (holomorphicTrace_continuous (deriv_holomorphic hg) hr.1.le hr.2)

private theorem radial_dist_sq {g : ℂ → ℂ} (hg : D12Complex.HolomorphicOn unitDisk g)
    {r s : ℝ} (hr : r ∈ Ioo 0 1) (hs : s ∈ Ioo 0 1) :
    dist (angularL2 (trace g r)) (angularL2 (trace g s)) ^ 2 =
      (2 * Real.pi) * ∑' n : ℕ, ‖coeff g n‖ ^ 2 * (r ^ n - s ^ n) ^ 2 := by
  have hcr := holomorphicTrace_continuous hg hr.1.le hr.2
  have hcs := holomorphicTrace_continuous hg hs.1.le hs.2
  have hlr := continuous_memLp_angle hcr
  have hls := continuous_memLp_angle hcs
  have h : ∀ k : ℤ, fourierCoeffOn two_pi_pos (fun t ↦ trace g r t - trace g s t) k =
      if 0 ≤ k then coeff g k.toNat * ((r : ℂ) ^ k.toNat - (s : ℂ) ^ k.toNat) else 0 := by
    intro k
    rw [fourierCoeffOn_sub_continuous hcr hcs, circleFourierCoeff g hg r hr.1.le hr.2,
      circleFourierCoeff g hg s hs.1.le hs.2]
    split_ifs <;> simp [mul_sub]
  have he := (hasSum_nonnegative_modes
    (a := fun n ↦ coeff g n * ((r : ℂ) ^ n - (s : ℂ) ^ n))
    (continuous_memLp_angle (hcr.sub hcs)) h).tsum_eq
  rw [angularL2_sub hlr hls] at he
  have hnorm (n : ℕ) :
      ‖coeff g n * ((r : ℂ) ^ n - (s : ℂ) ^ n)‖ ^ 2 =
        ‖coeff g n‖ ^ 2 * (r ^ n - s ^ n) ^ 2 := by
    rw [norm_mul, mul_pow, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp_rw [hnorm] at he
  rw [dist_eq_norm, he, ← mul_assoc, mul_inv_cancel₀ two_pi_pos.ne', one_mul]

/-- Bounded holomorphic functions have an \(L^2\) boundary trace along all radii. -/
theorem radialL2Limit : radialL2Limit_type := by
  intro g hg
  apply cauchy_map_iff_exists_tendsto.mp
  rw [cauchy_map_iff', Metric.uniformity_basis_dist.tendsto_right_iff]
  let l := 𝓝[<] (1 : ℝ)
  have he :
      Tendsto (fun a : ℝ × ℝ ↦ ∑' n : ℕ, ‖coeff g n‖ ^ 2 * (a.1 ^ n - a.2 ^ n) ^ 2)
        (l ×ˢ l) (𝓝 0) := by
    have ht (n : ℕ) :
        Tendsto (fun a : ℝ × ℝ ↦ ‖coeff g n‖ ^ 2 * (a.1 ^ n - a.2 ^ n) ^ 2)
          (l ×ˢ l) (𝓝 0) := by
      have hf : Tendsto (Prod.fst : ℝ × ℝ → ℝ) (l ×ˢ l) (𝓝 1) :=
        tendsto_fst.mono_right nhdsWithin_le_nhds
      have hs : Tendsto (Prod.snd : ℝ × ℝ → ℝ) (l ×ˢ l) (𝓝 1) :=
        tendsto_snd.mono_right nhdsWithin_le_nhds
      simpa using ((hf.pow n).sub (hs.pow n)).pow 2 |>.const_mul (‖coeff g n‖ ^ 2)
    simpa using tendsto_tsum_of_dominated_convergence (square_summable_coeff hg) ht
      ((eventually_good_radius.prod_mk eventually_good_radius).mono fun a ha n ↦ by
        have h₁ := pow_nonneg ha.1.1.le n
        have h₂ := pow_nonneg ha.2.1.le n
        have h₃ := pow_le_one₀ ha.1.1.le ha.1.2.le (n := n)
        have h₄ := pow_le_one₀ ha.2.1.le ha.2.2.le (n := n)
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith))
  have hnorm := (he.const_mul (2 * Real.pi)).congr'
    ((eventually_good_radius.prod_mk eventually_good_radius).mono fun a ha ↦
      (radial_dist_sq hg.1 ha.1 ha.2).symm)
  intro ε hε
  have hε' : 0 < ε ^ 2 := by positivity
  have hsmall := (Metric.tendsto_nhds.mp (by simpa using hnorm)) (ε ^ 2) hε'
  filter_upwards [hsmall] with a ha
  change dist (angularL2 (trace g a.1)) (angularL2 (trace g a.2)) < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at ha
  nlinarith [dist_nonneg (x := angularL2 (trace g a.1)) (y := angularL2 (trace g a.2))]

private theorem derivative_norm_sq {g : ℂ → ℂ} (hg : D12Complex.HolomorphicOn unitDisk g)
    {r : ℝ} (hr : r ∈ Ioo 0 1) :
    ‖angularL2 (weightedDerivative g r)‖ ^ 2 =
      (2 * Real.pi) * ∑' n : ℕ, ‖coeff g (n + 1)‖ ^ 2 * ((1 - r) * (n + 1 : ℝ) * r ^ n) ^ 2 := by
  have h : ∀ k : ℤ, fourierCoeffOn two_pi_pos (weightedDerivative g r) k =
      if 0 ≤ k then (((1 - r : ℝ) : ℂ) * (k.toNat + 1 : ℂ) * (r : ℂ) ^ k.toNat) *
        coeff g (k.toNat + 1) else 0 := by
    intro k
    change fourierCoeffOn two_pi_pos (fun t ↦ ((1 - r : ℝ) : ℂ) * trace (deriv g) r t) k = _
    rw [fourierCoeffOn.const_mul,
      circleFourierCoeff (deriv g) (deriv_holomorphic hg) r hr.1.le hr.2, coeff_deriv]
    split_ifs <;> ring
  have he := (hasSum_nonnegative_modes
    (a := fun n ↦ (((1 - r : ℝ) : ℂ) * (n + 1 : ℂ) * (r : ℂ) ^ n) * coeff g (n + 1))
    (continuous_memLp_angle (weightedDerivative_continuous hg hr)) h).tsum_eq
  have hn (n : ℕ) :
      ‖(((1 - r : ℝ) : ℂ) * (n + 1 : ℂ) * (r : ℂ) ^ n) * coeff g (n + 1)‖ ^ 2 =
        ‖coeff g (n + 1)‖ ^ 2 * ((1 - r) * (n + 1 : ℝ) * r ^ n) ^ 2 := by
    have hc : ((n + 1 : ℝ) : ℂ) = (n + 1 : ℂ) := by push_cast; rfl
    rw [← hc, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul, norm_mul,
      mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_comm]
  simp_rw [hn] at he
  rw [he, ← mul_assoc, mul_inv_cancel₀ two_pi_pos.ne', one_mul]

/-- The derivative weighted by the distance to the unit circle tends to zero in \(L^2\). -/
theorem radialDerivativeL2 : radialDerivativeL2_type := by
  intro g hg
  have ht (n : ℕ) : Tendsto (fun r : ℝ ↦
      ‖coeff g (n + 1)‖ ^ 2 * ((1 - r) * (n + 1 : ℝ) * r ^ n) ^ 2)
      (𝓝[<] 1) (𝓝 0) := by
    have hc : Continuous (fun r : ℝ ↦
        ‖coeff g (n + 1)‖ ^ 2 * ((1 - r) * (n + 1 : ℝ) * r ^ n) ^ 2) := by fun_prop
    simpa [ContinuousWithinAt] using (hc.continuousAt (x := (1 : ℝ))).continuousWithinAt (s := Iio 1)
  have he : Tendsto (fun r : ℝ ↦ ∑' n : ℕ,
      ‖coeff g (n + 1)‖ ^ 2 * ((1 - r) * (n + 1 : ℝ) * r ^ n) ^ 2) (𝓝[<] 1) (𝓝 0) := by
    simpa using tendsto_tsum_of_dominated_convergence
      ((summable_nat_add_iff 1).mpr (square_summable_coeff hg)) ht
      (eventually_good_radius.mono fun r hr n ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_of_le_one_right (sq_nonneg _)
          (by have := derivative_weight_le_one hr n
              have : 0 ≤ (1 - r) * (n + 1 : ℝ) * r ^ n :=
                mul_nonneg (mul_nonneg (sub_nonneg.mpr hr.2.le) (by positivity)) (pow_nonneg hr.1.le _)
              nlinarith))
  have hnorm : Tendsto (fun r ↦ ‖angularL2 (weightedDerivative g r)‖ ^ 2) (𝓝[<] 1) (𝓝 0) := by
    have hcongr := (he.const_mul (2 * Real.pi)).congr'
      (eventually_good_radius.mono fun r hr ↦ (derivative_norm_sq hg.1 hr).symm)
    simpa using hcongr
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hnorm (ε ^ 2) (by positivity)] with r hr
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hr
  rw [dist_zero_right]
  nlinarith [norm_nonneg (angularL2 (weightedDerivative g r))]

private theorem ae_tendsto_of_summable_norm {F : ℕ → BoundaryL2}
    (hF : Summable fun n ↦ ‖F n‖) :
    ∀ᵐ t ∂angleMeasure, Tendsto (fun n ↦ F n t) atTop (𝓝 0) := by
  have h := tsum_enorm_ne_top_iff_summable_norm.mpr hF
  simp only [Lp.enorm_def] at h
  filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top (p := 2) (by norm_num) h] with t ht
  exact tendsto_zero_iff_norm_tendsto_zero.mpr ht.tendsto_atTop_zero

private theorem ae_trace_limit {F : ℕ → ℝ → ℂ} {G : BoundaryL2}
    (hF : ∀ n, MemLp (F n) 2 angleMeasure)
    (hs : Summable fun n ↦ ‖angularL2 (F n) - G‖) :
    ∀ᵐ t ∂angleMeasure, Tendsto (fun n ↦ F n t) atTop (𝓝 (G t)) := by
  have h : ∀ᵐ t ∂angleMeasure, ∀ n, (angularL2 (F n) - G : BoundaryL2) t = F n t - G t :=
    ae_all_iff.mpr fun n ↦ by
      filter_upwards [Lp.coeFn_sub (angularL2 (F n)) G, angularL2_ae (hF n)] with t ha hb
      rw [ha, Pi.sub_apply, hb]
  filter_upwards [h, ae_tendsto_of_summable_norm hs] with t ht hc
  have he : (fun n ↦ (angularL2 (F n) - G : BoundaryL2) t) = (fun n ↦ F n t - G t) :=
    funext ht
  rw [he] at hc
  simpa using hc.add_const (G t)

/-- A single increasing sequence realizes the two trace limits and the derivative limit. -/
theorem commonRadialSubsequence : commonRadialSubsequence_type := by
  intro p b hp hb
  obtain ⟨P, hP⟩ := radialL2Limit p hp
  obtain ⟨B, hB⟩ := radialL2Limit b hb
  have hD := radialDerivativeL2 p hp
  let E (r : ℝ) := ‖angularL2 (trace p r) - P‖ +
      ‖angularL2 (trace b r) - B‖ + ‖angularL2 (weightedDerivative p r)‖
  have hE : Tendsto E (𝓝[<] 1) (𝓝 0) := by
    have hPc : Tendsto (fun _ : ℝ ↦ P) (𝓝[<] 1) (𝓝 P) := tendsto_const_nhds
    have hBc : Tendsto (fun _ : ℝ ↦ B) (𝓝[<] 1) (𝓝 B) := tendsto_const_nhds
    simpa [E] using (((hP.sub hPc).norm).add ((hB.sub hBc).norm)).add hD.norm
  obtain ⟨u, hum, hu, hu₁⟩ := exists_seq_strictMono_tendsto' (show (0 : ℝ) < 1 by norm_num)
  have hul : Tendsto u atTop (𝓝[<] 1) :=
    tendsto_nhdsWithin_iff.mpr ⟨hu₁, Eventually.of_forall fun n ↦ (hu n).2⟩
  let V (n : ℕ) := {s : ℝ | E s < (1 / 2 : ℝ) ^ n}
  have hV (n : ℕ) : V n ∈ 𝓝[<] (1 : ℝ) :=
    hE.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ n))
  obtain ⟨φ, hφ, hsmall⟩ := hul.subseq_mem hV
  let r := u ∘ φ
  have hr (n : ℕ) : r n ∈ Ioo 0 1 := hu (φ n)
  have hgeom : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hbound (n : ℕ) : E (r n) ≤ (1 / 2 : ℝ) ^ n := (hsmall n).le
  refine ⟨P, B, r, hP, hB, hum.comp hφ, hr, hu₁.comp hφ.tendsto_atTop, ?_, ?_⟩
  · apply hgeom.of_nonneg_of_le (fun _ ↦ by positivity)
    intro n
    have hE₀ : 0 ≤ E (r n) := by dsimp [E]; positivity
    have hE₁ : E (r n) ≤ 1 :=
      (hbound n).trans (pow_le_one₀ (by norm_num) (by norm_num))
    have hsq : E (r n) ^ 2 ≤ E (r n) := by nlinarith
    unfold E at hsq
    have hp₀ := norm_nonneg (angularL2 (trace p (r n)) - P)
    have hb₀ := norm_nonneg (angularL2 (trace b (r n)) - B)
    have hd₀ := norm_nonneg (angularL2 (weightedDerivative p (r n)))
    refine le_trans ?_ (hbound n)
    unfold E
    nlinarith [mul_nonneg hp₀ hb₀, mul_nonneg hp₀ hd₀, mul_nonneg hb₀ hd₀]
  · have hsp : Summable fun n ↦ ‖angularL2 (trace p (r n)) - P‖ :=
      hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ le_trans
        (show _ ≤ E (r n) by
          unfold E
          linarith [norm_nonneg (angularL2 (trace b (r n)) - B),
            norm_nonneg (angularL2 (weightedDerivative p (r n)))]) (hbound n)
    have hsb : Summable fun n ↦ ‖angularL2 (trace b (r n)) - B‖ :=
      hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ le_trans
        (show _ ≤ E (r n) by
          unfold E
          linarith [norm_nonneg (angularL2 (trace p (r n)) - P),
            norm_nonneg (angularL2 (weightedDerivative p (r n)))]) (hbound n)
    have hsd : Summable fun n ↦ ‖angularL2 (weightedDerivative p (r n)) - (0 : BoundaryL2)‖ :=
      hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ le_trans
        (show _ ≤ E (r n) by
          simp only [sub_zero, E]
          linarith [norm_nonneg (angularL2 (trace p (r n)) - P),
            norm_nonneg (angularL2 (trace b (r n)) - B)])
        (hbound n)
    have hpa := ae_trace_limit (fun n ↦ continuous_memLp_angle
      (holomorphicTrace_continuous hp.1 (hr n).1.le (hr n).2)) hsp
    have hba := ae_trace_limit (fun n ↦ continuous_memLp_angle
      (holomorphicTrace_continuous hb.1 (hr n).1.le (hr n).2)) hsb
    have hda := ae_trace_limit (fun n ↦ continuous_memLp_angle
      (weightedDerivative_continuous hp.1 (hr n))) hsd
    filter_upwards [hpa, hba, hda, Lp.coeFn_zero (E := ℂ) (p := 2) (μ := angleMeasure)]
      with t hpt hbt hdt hzero
    rw [hzero] at hdt
    exact ⟨hpt, hbt, hdt⟩

private theorem planeCharts_differentiable {S : Set ℂ} {f : ℂ → ℂ}
    (h : HolomorphicInChartsOn planeCharts planeCharts S f) :
    D12Complex.HolomorphicOn S f := by
  refine ⟨h.1, fun x hx ↦ ?_⟩
  obtain ⟨c, hc, e, he, _, _, W, hW, _, _, _, hdiff⟩ := h.2.2 x hx
  change c = PartialEquiv.refl ℂ at hc
  change e = PartialEquiv.refl ℂ at he
  subst c
  subst e
  exact hdiff.2 x hW

/-- A continuous right inverse of the covering is holomorphic where it is defined. -/
private theorem sheet_holomorphic {U S : Set ℂ} {p g : ℂ → ℂ}
    (hp : PlaneHolomorphicCover unitDisk U p)
    (hS : IsOpen S) (hc : ContinuousOn g S)
    (hg : MapsTo g S unitDisk) (hinv : RightInvOn g p S) :
    D12Complex.HolomorphicOn S g := by
  refine ⟨hS, fun w hw ↦ ?_⟩
  obtain ⟨W, Z, j, hgw, hW, _, _, _, _, hjp, _, hj⟩ := hp.2.2.2 (g w) (hg hw)
  have hleft := hjp hgw
  have hZ : w ∈ Z := by simpa only [hinv hw] using ‹MapsTo p W Z› hgw
  have hnearW := (hc w hw).eventually (hW.mem_nhds hgw)
  have hnearS : ∀ᶠ v in 𝓝[S] w, v ∈ S := self_mem_nhdsWithin
  have he : g =ᶠ[𝓝 w] j := by
    rw [← hS.nhdsWithin_eq hw]
    filter_upwards [hnearW, hnearS] with v hv hvs
    simpa only [hinv hvs] using (hjp hv).symm
  exact (planeCharts_differentiable hj).2 w hZ |>.congr_of_eventuallyEq he

private theorem holomorphicSheets {U : Set ℂ} {p : ℂ → ℂ}
    (hp : PlaneHolomorphicCover unitDisk U p) {q : ℂ} (hq : q ∈ U) :
    ∃ S : Set ℂ, IsOpen S ∧ q ∈ S ∧
      ∀ z ∈ unitDisk, p z ∈ S →
        ∃ g : ℂ → ℂ, D12Complex.HolomorphicOn S g ∧
          MapsTo g S unitDisk ∧ RightInvOn g p S ∧ g (p z) = z := by
  classical
  obtain ⟨m, _, hcover⟩ := hp.2.2.1
  obtain ⟨_, V, hqV, hV, _, H, hH⟩ := hcover ⟨q, hq⟩
  let S : Set ℂ := Subtype.val '' V
  have hS : IsOpen S := hp.1.isOpenMap_subtype_val _ hV
  refine ⟨S, hS, ⟨⟨q, hq⟩, hqV, rfl⟩, ?_⟩
  have hSU (w : S) : w.val ∈ U := by
    obtain ⟨v, _, hv⟩ := w.property
    exact hv ▸ v.property
  let lift (w : S) : V := ⟨⟨w, hSU w⟩, by
    obtain ⟨v, hv, he⟩ := w.property
    have hev : v = ⟨w, hSU w⟩ := Subtype.ext he
    rwa [hev] at hv⟩
  have hlift : Continuous lift := by unfold lift; fun_prop
  intro z hz hpz
  have hzV : m.restrict p unitDisk U ⟨z, hz⟩ ∈ V := (lift ⟨p z, hpz⟩).property
  let a : (m.restrict p unitDisk U) ⁻¹' V := ⟨⟨z, hz⟩, hzV⟩
  let branch (w : S) : ℂ := (H.symm (lift w, (H a).2)).val.val
  let g (w : ℂ) : ℂ := if hw : w ∈ S then branch ⟨w, hw⟩ else 0
  have hg (w : S) : g w = branch w := dite_eq_left w.property
  have hcont : ContinuousOn g S := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous branch := by unfold branch; fun_prop
    exact hc.congr (fun w ↦ (hg w).symm)
  have hm : MapsTo g S unitDisk := by
    intro w hw
    rw [show g w = branch ⟨w, hw⟩ from hg ⟨w, hw⟩]
    exact (H.symm (lift ⟨w, hw⟩, (H a).2)).val.property
  have hi : RightInvOn g p S := by
    intro w hw
    rw [show g w = branch ⟨w, hw⟩ from hg ⟨w, hw⟩]
    have he := hH (H.symm (lift ⟨w, hw⟩, (H a).2))
    rw [H.apply_symm_apply] at he
    exact congrArg Subtype.val he.symm
  refine ⟨g, sheet_holomorphic hp hS hcont hm hi, hm, hi, ?_⟩
  have he : (lift ⟨p z, hpz⟩, (H a).2) = H a :=
    Prod.ext (Subtype.ext ((hH a).symm)) rfl
  rw [show g (p z) = branch ⟨p z, hpz⟩ from hg ⟨p z, hpz⟩]
  change (H.symm (lift ⟨p z, hpz⟩, (H a).2)).val.val = z
  rw [he, H.symm_apply_apply]

private theorem inverse_derivative_bound {S : Set ℂ} {p g : ℂ → ℂ} {z : ℂ} {d : ℝ}
    (hp : DifferentiableAt ℂ p z) (hg : D12Complex.HolomorphicOn S g)
    (hm : MapsTo g S unitDisk) (hi : RightInvOn g p S) (hgz : g (p z) = z)
    (hd : 0 < d) (hball : Metric.ball (p z) d ⊆ S) :
    d ≤ (1 - ‖z‖ ^ 2) * ‖deriv p z‖ := by
  let a (w : ℂ) := p z + (d : ℂ) * w
  have ha (w : ℂ) : HasDerivAt a (d : ℂ) w := by
    simpa [a] using (((hasDerivAt_id w).const_mul (d : ℂ)).const_add (p z))
  have ham : MapsTo a unitDisk (Metric.ball (p z) d) := by
    intro w hw
    have hw₁ : ‖w‖ < 1 := by simpa [unitDisk, Specs.YeChenExp.Base.unitDisk,
      Specs.YeChenExp.Base.disk, Metric.mem_ball] using hw
    rw [Metric.mem_ball, dist_eq_norm]
    simp only [a, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hd]
    exact mul_lt_of_lt_one_right hd hw₁
  have hF : D12Complex.HolomorphicOn unitDisk (g ∘ a) :=
    ⟨Metric.isOpen_ball, fun w hw ↦
      (hg.2 _ (hball (ham hw))).comp w (ha w).differentiableAt⟩
  have hFmap : MapsTo (g ∘ a) unitDisk unitDisk := hm.comp (fun _ hw ↦ hball (ham hw))
  have h0 : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self zero_lt_one
  have ha0 : a 0 = p z := by simp [a]
  have hS := hball (Metric.mem_ball_self hd)
  have hdg : HasDerivAt g (deriv g (p z)) (p z) := (hg.2 _ hS).hasDerivAt
  have hdga : HasDerivAt g (deriv g (p z)) (a 0) := by rwa [ha0]
  have hchain := hdga.comp 0 (ha 0)
  have hSP := D12Complex.SchwarzPick.derivative_le (g ∘ a) hF hFmap 0 h0
  change ‖deriv (g ∘ a) 0‖ / (1 - ‖(g ∘ a) 0‖ ^ 2) ≤ 1 / (1 - ‖(0 : ℂ)‖ ^ 2) at hSP
  rw [hchain.deriv, Function.comp_apply, ha0, hgz, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hd] at hSP
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_zero, div_one] at hSP
  have hz₁ : ‖z‖ < 1 := by
    have hz := hm hS
    rw [hgz] at hz
    change z ∈ Metric.ball (0 : ℂ) 1 at hz
    simpa [Metric.mem_ball] using hz
  have hden : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hprod := (div_le_iff₀ hden).mp hSP
  have hid : p ∘ g =ᶠ[𝓝 (p z)] id := by
    filter_upwards [hg.1.mem_nhds hS] with w hw
    exact hi hw
  have hpd : HasDerivAt p (deriv p z) (g (p z)) := by
    rw [hgz]
    exact hp.hasDerivAt
  have hpg := hpd.comp (p z) hdg
  have hchain₁ : deriv p z * deriv g (p z) = 1 := by
    rw [← hpg.deriv, hid.deriv_eq]
    exact (hasDerivAt_id (p z)).deriv
  have hn := congrArg norm hchain₁
  rw [norm_mul, norm_one] at hn
  calc
    d = (‖deriv g (p z)‖ * d) * ‖deriv p z‖ := by
      rw [mul_comm ‖deriv g (p z)‖ d, mul_assoc, mul_comm ‖deriv g (p z)‖, hn, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by simpa using hprod) (norm_nonneg _)

/-- A radial subsequential limit of a disk cover lies on the boundary if the
weighted derivatives along that subsequence tend to zero. -/
theorem radialCoverLimit_mem_frontier : radialCoverLimit_mem_frontier_type := by
  intro U p hp r hr t q hq hder
  obtain ⟨m, _, _⟩ := hp.2.2.1
  have hclose : q ∈ closure U :=
    mem_closure_of_tendsto hq (Eventually.of_forall fun n ↦ m (radialPoint_mem (hr n).1.le (hr n).2 t))
  rw [frontier, Set.mem_sdiff, hp.1.interior_eq]
  refine ⟨hclose, fun hqU ↦ ?_⟩
  obtain ⟨S, hS, hqS, hsheets⟩ := holomorphicSheets hp hqU
  obtain ⟨R, hR, hRS⟩ := Metric.mem_nhds_iff.mp (hS.mem_nhds hqS)
  let d := R / 2
  have hd : 0 < d := by dsimp [d]; positivity
  have he : ∀ᶠ n in atTop, trace p (r n) t ∈ Metric.ball q d :=
    hq.eventually (Metric.ball_mem_nhds q hd)
  have hbound : ∀ᶠ n in atTop, d / 2 ≤ ‖weightedDerivative p (r n) t‖ := by
    filter_upwards [he] with n hn
    let z := radialPoint (r n) t
    have hz : z ∈ unitDisk := radialPoint_mem (hr n).1.le (hr n).2 t
    change p z ∈ Metric.ball q d at hn
    have hball : Metric.ball (p z) d ⊆ S := by
      intro w hw
      apply hRS
      rw [Metric.mem_ball] at hw hn ⊢
      dsimp [d] at hw hn
      linarith [dist_triangle w (p z) q]
    obtain ⟨g, hg, hm, hi, hgz⟩ := hsheets z hz (hball (Metric.mem_ball_self hd))
    have hl := inverse_derivative_bound ((planeCharts_differentiable hp.2.1).2 z hz)
      hg hm hi hgz hd hball
    have hz' : ‖z‖ = r n := norm_radialPoint (hr n).1.le t
    rw [hz'] at hl
    change d / 2 ≤ ‖((1 - r n : ℝ) : ℂ) * deriv p z‖
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr (hr n).2)]
    calc
      d / 2 ≤ (1 - r n ^ 2) * ‖deriv p z‖ / 2 := by linarith
      _ = ((1 - r n) * ‖deriv p z‖) * ((1 + r n) / 2) := by ring
      _ ≤ (1 - r n) * ‖deriv p z‖ :=
        mul_le_of_le_one_right
          (mul_nonneg (sub_nonneg.mpr (hr n).2.le) (norm_nonneg _)) (by linarith [(hr n).2])
  have hz : d / 2 ≤ 0 := ge_of_tendsto (by simpa using hder.norm) hbound
  linarith

/-- Apply the pointwise covering result to the traces from a common subsequence. -/
theorem ae_radialCoverLimit_mem_frontier {U : Set ℂ} {p : ℂ → ℂ}
    (hp : PlaneHolomorphicCover unitDisk U p) {r : ℕ → ℝ}
    (hr : ∀ n, r n ∈ Ioo 0 1) {P : ℝ → ℂ}
    (h : ∀ᵐ t ∂angleMeasure,
      Tendsto (fun n ↦ trace p (r n) t) atTop (𝓝 (P t)) ∧
      Tendsto (fun n ↦ weightedDerivative p (r n) t) atTop (𝓝 0)) :
    ∀ᵐ t ∂angleMeasure, P t ∈ frontier U := by
  filter_upwards [h] with t ht
  exact radialCoverLimit_mem_frontier U p hp r hr t (P t) ht.1 ht.2

end YeChenExp

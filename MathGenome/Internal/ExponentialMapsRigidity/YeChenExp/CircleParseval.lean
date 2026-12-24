import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CircleParseval
import Mathlib.Analysis.Normed.Group.FunctionSeries

noncomputable section

open MeasureTheory Set Filter AddCircle
open scoped Topology

namespace YeChenExp

open Specs.YeChenExp.CircleParseval

private theorem diskDifferentiable {g : ℂ → ℂ}
    (hg : D12Complex.HolomorphicOn Specs.YeChenExp.Base.unitDisk g) :
    DifferentiableOn ℂ g (Metric.ball 0 1) :=
  fun z hz => (hg.2 z hz).differentiableWithinAt

private theorem summableTaylorNorm {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) :
    Summable (fun n : ℕ => ‖coeff g n‖ * r ^ n) := by
  obtain ⟨R, hrR, hR₁⟩ := exists_between hr₁
  have hR := hr.trans_lt hrR
  lift R to NNReal using hR.le
  lift r to NNReal using hr
  have hp := (hg.mono (Metric.closedBall_subset_ball hR₁)).hasFPowerSeriesOnBall
    (R := R) (by exact_mod_cast hR)
  have hrad : (r : ENNReal) < (cauchyPowerSeries g 0 R).radius :=
    lt_of_lt_of_le (by exact_mod_cast hrR) hp.r_le
  refine (FormalMultilinearSeries.summable_norm_mul_pow _ hrad).of_nonneg_of_le
    (fun n => by positivity) (fun n => ?_)
  have heq : coeff g n = cauchyPowerSeries g 0 R n (fun _ => 1) := by
    have h := hp.factorial_smul (1 : ℂ) n
    rw [← iteratedDeriv_eq_iteratedFDeriv, nsmul_eq_mul] at h
    rw [coeff, ← h, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast n.factorial_ne_zero), one_mul]
  rw [heq]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  simpa only [norm_one, Finset.prod_const, Finset.card_fin, one_pow, mul_one] using
    (cauchyPowerSeries g 0 R n).le_opNorm (fun _ => 1)

private theorem uniformTaylor {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) :
    TendstoUniformlyOn
      (fun N z => ∑ n ∈ Finset.range N, coeff g n * z ^ n)
      g atTop (Metric.closedBall (0 : ℂ) r) := by
  refine (tendstoUniformlyOn_tsum_nat (summableTaylorNorm hg hr hr₁)
    (f := fun n z => coeff g n * z ^ n) (s := Metric.closedBall (0 : ℂ) r)
    (fun n z hz => ?_)).congr_right (fun z hz => ?_)
  · rw [norm_mul, norm_pow]
    simp only [Metric.mem_closedBall, dist_zero_right] at hz
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz _) (norm_nonneg _)
  · simpa only [coeff, sub_zero] using
      Complex.taylorSeries_eq_on_ball' (Metric.closedBall_subset_ball hr₁ hz) hg

theorem taylorSeries_conditional : taylorSeries_type := by
  intro g hg r hr hr₁
  have hd := diskDifferentiable hg
  refine ⟨uniformTaylor hd hr hr₁, ?_⟩
  have hcoeff (n : ℕ) : coeff (deriv g) n = (n + 1 : ℂ) * coeff g (n + 1) := by
    rw [coeff, coeff, ← iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one]
    have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    field_simp
  simpa only [hcoeff] using uniformTaylor (hd.deriv Metric.isOpen_ball) hr hr₁

private theorem polar_mem_disk {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) (t : ℝ) :
    (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ∈ Metric.ball (0 : ℂ) 1 := by
  simpa [Metric.mem_ball, norm_mul, Complex.norm_exp_ofReal_mul_I, abs_of_nonneg hr] using hr₁

private theorem fourier_angle (n : ℕ) (t : ℝ) :
    fourier (T := 2 * Real.pi) (n : ℤ) (t : AddCircle (2 * Real.pi)) =
      Complex.exp ((t : ℂ) * Complex.I) ^ n := by
  rw [fourier_coe_apply, ← Complex.exp_nat_mul, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Int.cast_natCast]
  congr 1
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

private theorem circleFourierAux {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) (k : ℤ) :
    fourierCoeffOn two_pi_pos (trace g r) k =
      if 0 ≤ k then coeff g k.toNat * (r : ℂ) ^ k.toNat else 0 := by
  let : Fact (0 < 2 * Real.pi) := ⟨two_pi_pos⟩
  let a (n : ℕ) : ℂ := coeff g n * (r : ℂ) ^ n
  let term (n : ℕ) : C(AddCircle (2 * Real.pi), ℂ) := a n • fourier (n : ℤ)
  have hs : Summable term := by
    apply Summable.of_norm
    simpa [term, a, norm_smul, fourier_norm, norm_mul, norm_pow, abs_of_nonneg hr] using
      summableTaylorNorm hg hr hr₁
  let F := ∑' n, term n
  have hF (t : ℝ) : F (t : AddCircle (2 * Real.pi)) = trace g r t := by
    have h := (ContinuousMap.evalCLM ℂ (t : AddCircle (2 * Real.pi))).hasSum hs.hasSum
    have ht := Complex.hasSum_taylorSeries_on_ball hg (polar_mem_disk hr hr₁ t)
    refine h.unique ?_
    change HasSum _ (g ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)))
    convert ht using 1
    funext n
    simp only [ContinuousMap.evalCLM_apply, term, ContinuousMap.smul_apply, smul_eq_mul,
      fourier_angle, a, sub_zero, mul_pow, coeff]
    ring
  have hOn : fourierCoeffOn two_pi_pos (trace g r) k = fourierCoeff F k := by
    rw [fourierCoeffOn_eq_integral, fourierCoeff_eq_intervalIntegral F k 0]
    simp only [sub_zero, zero_add]
    congr 1
    exact intervalIntegral.integral_congr fun t _ => by rw [fourier_coe_apply, fourier_coe_apply, sub_zero, hF]
  let L : C(AddCircle (2 * Real.pi), ℂ) →L[ℂ] ℂ :=
    (innerSL ℂ (fourierBasis (T := 2 * Real.pi) k)).comp (ContinuousMap.toLp 2 haarAddCircle ℂ)
  have hL (f : C(AddCircle (2 * Real.pi), ℂ)) : L f = fourierCoeff f k := by
    rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, ← HilbertBasis.repr_apply_apply,
      fourierBasis_repr, fourierCoeff_toLp]
  let mode (n : ℕ) := a n * (Pi.single (n : ℤ) (1 : ℂ) : ℤ → ℂ) k
  have hsum : HasSum mode (fourierCoeff F k) := by
    rw [← hL]
    convert L.hasSum hs.hasSum using 1
    funext n
    rw [hL]
    change mode n = fourierCoeff (a n • (fourier (n : ℤ) : AddCircle (2 * Real.pi) → ℂ)) k
    rw [fourierCoeff.const_smul, fourierCoeff_fourier, smul_eq_mul]
  rw [hOn]
  split_ifs with hk
  · have hk' : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk
    have hsingle : HasSum mode (mode k.toNat) := by
      apply hasSum_single k.toNat
      intro n hn
      have hne : k ≠ (n : ℤ) := by omega
      simp [mode, Pi.single_eq_of_ne hne]
    simpa [mode, hk'] using hsum.unique hsingle
  · have hzero : mode = 0 := by
      funext n
      have hne : k ≠ (n : ℤ) := by omega
      simp [mode, Pi.single_eq_of_ne hne]
    rw [hzero] at hsum
    exact hsum.unique (hasSum_zero (α := ℂ) (β := ℕ))

theorem circleFourierCoeff_conditional : circleFourierCoeff_type := by
  intro g hg r hr hr₁ k
  exact circleFourierAux (diskDifferentiable hg) hr hr₁ k

theorem circleParseval_conditional : circleParseval_type := by
  intro g hg r hr hr₁
  have hc : Continuous (trace g r) := by
    apply (diskDifferentiable hg).continuousOn.comp_continuous _ (polar_mem_disk hr hr₁)
    fun_prop
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) (2 * Real.pi)) hc.continuousOn
  have hLp : MemLp (trace g r) 2 (volume.restrict (Ioc 0 (2 * Real.pi))) :=
    MemLp.of_bound hc.aestronglyMeasurable M
      ((ae_restrict_iff' measurableSet_Ioc).2
        (Eventually.of_forall fun t ht => hM t (Ioc_subset_Icc_self ht)))
  have hs := hasSum_sq_fourierCoeffOn two_pi_pos hLp
  have hz (k : ℤ) (hk : k ∉ Set.range (fun n : ℕ => (n : ℤ))) :
      ‖fourierCoeffOn two_pi_pos (trace g r) k‖ ^ 2 = 0 := by
    have hneg : ¬0 ≤ k := fun hn => hk ⟨k.toNat, Int.toNat_of_nonneg hn⟩
    rw [circleFourierCoeff_conditional g hg r hr hr₁, ite_eq_right hneg, norm_zero, zero_pow (by decide)]
  have hinj : Function.Injective (fun n : ℕ => (n : ℤ)) := by
    intro a b h
    exact Int.ofNat.inj h
  have hNat := (hinj.hasSum_iff hz).mpr hs
  simpa [Function.comp_def, circleFourierCoeff_conditional g hg r hr hr₁, norm_mul, norm_pow,
    abs_of_nonneg hr, mul_pow, pow_mul, mul_comm (2 : ℕ), smul_eq_mul] using hNat

end YeChenExp

theorem _root_.«YeChenExp».«circleFourierCoeff» : _root_.«Specs».«YeChenExp».«CircleParseval».«circleFourierCoeff_type» :=
  @_root_.«YeChenExp».«circleFourierCoeff_conditional»
theorem _root_.«YeChenExp».«circleParseval» : _root_.«Specs».«YeChenExp».«CircleParseval».«circleParseval_type» :=
  @_root_.«YeChenExp».«circleParseval_conditional»
theorem _root_.«YeChenExp».«taylorSeries» : _root_.«Specs».«YeChenExp».«CircleParseval».«taylorSeries_type» :=
  @_root_.«YeChenExp».«taylorSeries_conditional»

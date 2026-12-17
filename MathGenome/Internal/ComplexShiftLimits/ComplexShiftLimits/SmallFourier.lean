import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.SmallPrimeMoments
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.SmallPartMoments
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.SmallFourier
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology Nat

namespace ComplexShiftLimits

open NoiseDataSpec (Angle JumpMeasure IsJumpLaw jumpExponent angleCentre principalAngle)
open NoiseSpec (PartSize IsIntervalStepMark poissonDirichletOne fourierMoment)
open ShiftLimits.ListsSpec (LengthSequence)
open SmallPrimeMomentsSpec SmallPartMomentsSpec SmallFourierSpec

noncomputable section

private theorem entire_mgf {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} (h : integrableExpSet X μ = univ) :
    Differentiable ℂ (complexMGF X μ) := fun z =>
  (hasDerivAt_complexMGF (show z.re ∈ interior (integrableExpSet X μ) by simp [h])).differentiableAt

private theorem mgf_derivative_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} (h : integrableExpSet X μ = univ) (k : ℕ) :
    iteratedDeriv k (complexMGF X μ) 0 = ((∫ x, X x ^ k ∂μ : ℝ) : ℂ) := by
  rw [iteratedDeriv_complexMGF (show (0 : ℂ).re ∈ interior (integrableExpSet X μ) by simp [h])]
  simp only [zero_mul, Complex.exp_zero, mul_one, ← Complex.ofReal_pow, integral_complex_ofReal]

private theorem derivatives_tendsto {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hF : ∀ j, Differentiable ℂ (F j))
    (h : ∀ R : ℝ, 0 ≤ R → TendstoUniformlyOn F f atTop (Metric.closedBall 0 R))
    (k : ℕ) : Tendsto (fun j => iteratedDeriv k (F j) 0) atTop (𝓝 (iteratedDeriv k f 0)) := by
  have hl : TendstoLocallyUniformlyOn F f atTop univ := by
    apply (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mpr
    intro K _ hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    exact (h (max R 0) (le_max_right _ _)).mono
      (hR.trans (Metric.closedBall_subset_closedBall (le_max_left _ _)))
  have hh (n : ℕ) (j : ℕ) : Differentiable ℂ (iteratedDeriv n (F j)) := by
    induction n with
    | zero => simpa using hF j
    | succ n hn => simpa only [iteratedDeriv_succ] using hn.deriv
  have hd (n : ℕ) : TendstoLocallyUniformlyOn (fun j => iteratedDeriv n (F j))
      (iteratedDeriv n f) atTop univ := by
    induction n with
    | zero => simpa using hl
    | succ n ih =>
      simpa only [iteratedDeriv_succ, Function.comp_def] using
        ih.deriv (Eventually.of_forall fun j => (hh n j).differentiableOn) isOpen_univ
  exact (hd k).tendsto_at (mem_univ (0 : ℂ))

private def weightedMeasure {Ω : Type*} [MeasurableSpace Ω] [Fintype Ω]
    (w : Ω → ℝ) : Measure Ω :=
  ∑ x, ENNReal.ofReal (w x) • Measure.dirac x

private instance weightedMeasure_finite {Ω : Type*} [MeasurableSpace Ω] [Fintype Ω]
    (w : Ω → ℝ) : IsFiniteMeasure (weightedMeasure w) := by
  unfold weightedMeasure
  haveI : ∀ x : Ω, IsFiniteMeasure (ENNReal.ofReal (w x) • Measure.dirac x) :=
    fun x => (Measure.dirac x).smul_finite (by simp)
  infer_instance

private theorem integral_weightedMeasure {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (f : Ω → E) :
    ∫ x, f x ∂weightedMeasure w = ∑ x, w x • f x := by
  rw [weightedMeasure, integral_finsetSum_measure]
  · simp [integral_smul_measure, hw]
  · intro x _
    let : IsFiniteMeasure (ENNReal.ofReal (w x) • Measure.dirac x) :=
      (Measure.dirac x).smul_finite (by simp)
    exact Integrable.of_finite

open private smallPrimes_prime from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.SmallPrimeMoments

private def independentWeight (s : Finset ℕ) (b : s → Bool) : ℝ :=
  ∏ p : s, if b p then (p.val : ℝ)⁻¹ else 1 - (p.val : ℝ)⁻¹

private theorem independentWeight_nonneg (N : ShiftSpec.Positive) (δ : ℝ)
    (b : smallPrimes N δ → Bool) : 0 ≤ independentWeight (smallPrimes N δ) b := by
  apply Finset.prod_nonneg
  intro p _
  have hp : 1 ≤ (p.val : ℝ) := by exact_mod_cast (smallPrimes_prime p.property).one_le
  split
  · positivity
  · exact sub_nonneg.mpr (inv_le_one_of_one_le₀ hp)

private theorem independent_derivative (N : ShiftSpec.Positive) (g : ShiftSpec.Phase)
    (δ : ℝ) :
    Differentiable ℂ (independentExponentialMoment N g δ) ∧
      ∀ k, iteratedDeriv k (independentExponentialMoment N g δ) 0 =
        (independentMoment N g δ k : ℂ) := by
  let s := smallPrimes N δ
  let μ := weightedMeasure (independentWeight s)
  let X := independentSum g s
  have hμ : integrableExpSet X μ = univ := by
    ext t
    simp only [mem_univ, iff_true, integrableExpSet, mem_ofPred_eq]
    exact Integrable.of_finite
  have he : complexMGF X μ = independentExponentialMoment N g δ := by
    funext z
    rw [complexMGF, integral_weightedMeasure _ (independentWeight_nonneg N δ)]
    simp [independentExponentialMoment, bernoulliAverage, independentWeight, s, X,
      Complex.real_smul]
    apply Finset.sum_congr rfl
    intro b _
    congr 1
    apply Finset.prod_congr rfl
    intro p _
    split <;> push_cast <;> rfl
  refine ⟨he ▸ entire_mgf hμ, fun k => ?_⟩
  rw [← he, mgf_derivative_zero hμ k, integral_weightedMeasure _ (independentWeight_nonneg N δ)]
  rfl

private theorem prime_moment_error (N : ℕ → ShiftSpec.Positive) (g : ℕ → ShiftSpec.Phase)
    (δ : ℕ → ℝ) (hN : Tendsto N atTop atTop) (hδ : Tendsto δ atTop (𝓝 0))
    {α : ℝ} (hα : 0 < α) (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ M : ShiftSpec.Positive,
      ((N j : ℕ) : ℝ) ^ α ≤ (M : ℕ) → M ≤ N j →
      |empiricalMoment (N j) M (g j) (δ j) k - independentMoment (N j) (g j) (δ j) k| < ε := by
  obtain ⟨C, hC, hc⟩ := smallPrimeMomentComparison k
  have hNt : Tendsto (fun j => ((N j : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_PNat_val_atTop_atTop.comp hN)
  have hk : ∀ᶠ j in atTop, (k : ℝ) * δ j < α / 2 := by
    have h := (tendsto_const_nhds (x := (k : ℝ))).mul hδ
    simp only [mul_zero] at h
    exact h.eventually_lt_const (by positivity)
  have hdecay : Tendsto (fun j => C * ((N j : ℕ) : ℝ) ^ (-(α / 2))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C)).mul
      ((tendsto_rpow_neg_atTop (by positivity : 0 < α / 2)).comp hNt)
  filter_upwards [hk, hdecay.eventually_lt_const hε] with j hj hsmall M hM hMN
  have hbase : 1 ≤ ((N j : ℕ) : ℝ) := by exact_mod_cast (N j).pos
  have hpos : 0 < ((N j : ℕ) : ℝ) := zero_lt_one.trans_le hbase
  have hMp : 0 < ((M : ℕ) : ℝ) := by exact_mod_cast M.pos
  refine (hc (N j) M (g j) (δ j) α hα hM hMN).trans_lt ?_
  calc
    _ ≤ C * ((N j : ℕ) : ℝ) ^ (α / 2) / ((N j : ℕ) : ℝ) ^ α := by
      gcongr
    _ = C * ((N j : ℕ) : ℝ) ^ (-(α / 2)) := by
      rw [mul_div_assoc, ← Real.rpow_sub hpos]
      congr 2
      ring
    _ < ε := hsmall

private theorem prime_moment_limit (N : ℕ → ShiftSpec.Positive) (g : ℕ → ShiftSpec.Phase)
    (δ : ℕ → ℝ) (B : JumpMeasure) (hN : Tendsto N atTop atTop)
    (hpoint : ∀ p : ℕ, p.Prime → Tendsto (fun j => g j p) atTop (𝓝 1))
    (henergy : ∃ C : ℝ, ∀ j, ShiftSpec.delta (N j) (g j) 1 ≤ C)
    (hanti : Antitone δ) (hδpos : ∀ j, 0 < δ j) (hδ : Tendsto δ atTop (𝓝 0))
    (hB : Tendsto (fun j => smallPrimeEnergy (N j) (g j) (δ j)) atTop (𝓝 B))
    {α : ℝ} (hα : 0 < α) (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ M : ShiftSpec.Positive,
      ((N j : ℕ) : ℝ) ^ α ≤ (M : ℕ) → M ≤ N j →
      ‖(empiricalMoment (N j) M (g j) (δ j) k : ℂ) -
        iteratedDeriv k (fun z => Complex.exp (jumpExponent B z)) 0‖ < ε := by
  have hl := derivatives_tendsto (fun j => (independent_derivative (N j) (g j) (δ j)).1)
    (fun R hR => (smallPrimeIndependentMomentLimit N g δ B
      hN hpoint henergy hanti hδpos hδ hB R hR).2.2) k
  simp only [(independent_derivative _ _ _).2] at hl
  have ht := (Metric.tendsto_nhds.mp hl) (ε / 2) (by positivity)
  filter_upwards [prime_moment_error N g δ hN hδ hα k (ε / 2) (by positivity), ht]
    with j hj hj' M hM hMN
  refine (norm_sub_le_norm_sub_add_norm_sub _ (independentMoment (N j) (g j) (δ j) k : ℂ) _).trans_lt ?_
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [dist_eq_norm] at hj'
  linarith [hj M hM hMN]

private theorem poisson_exp_integrable (r : ℝ≥0) (t a : ℝ) :
    Integrable (fun n : ℕ => Real.exp (t * ((n : ℝ) - a))) (poissonMeasure r) := by
  rw [integrable_poissonMeasure_iff]
  have h (n : ℕ) : Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / n ! *
      ‖Real.exp (t * ((n : ℝ) - a))‖ =
      (Real.exp (-(r : ℝ)) * Real.exp (-(t * a))) *
        (((r : ℝ) * Real.exp t) ^ n / n !) := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_sub, Real.exp_sub,
      mul_comm t (n : ℝ), Real.exp_nat_mul, mul_pow, Real.exp_neg]
    rw [Real.exp_neg]
    ring
  simpa only [h] using (Real.summable_pow_div_factorial ((r : ℝ) * Real.exp t)).mul_left
    (Real.exp (-(r : ℝ)) * Real.exp (-(t * a)))

private theorem poisson_exp_set (K : PartSize → Circle) (δ : ℝ) :
    integrableExpSet (smallPoissonSum K δ) (smallPoisson K δ) = univ := by
  ext t
  simp only [mem_univ, iff_true, integrableExpSet, mem_ofPred_eq]
  let f (u : smallAngles K δ) (n : ℕ) : ℝ :=
    Real.exp ((t * ((u : Angle) : ℝ)) * ((n : ℝ) - (smallRate K δ u : ℝ)))
  have h (c : smallAngles K δ → ℕ) :
      Real.exp (t * smallPoissonSum K δ c) = ∏ u, f u (c u) := by
    simp [smallPoissonSum, f, Finset.mul_sum, Real.exp_sum, mul_assoc]
  simp_rw [h]
  exact Integrable.fintype_prod_dep fun u => poisson_exp_integrable _ _ _

private theorem part_moment_limit (K : ℕ → PartSize → Circle) (δ : ℕ → ℝ) (B : JumpMeasure)
    (hK : ∀ j, IsIntervalStepMark (K j)) (hδpos : ∀ j, 0 < δ j)
    (hδ : Tendsto δ atTop (𝓝 0))
    (hB : Tendsto (fun j => smallEnergy (K j) (δ j)) atTop (𝓝 B))
    {α : ℝ} (hα : 0 < α) (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ s ∈ Icc α 1,
      ‖((∫ a, (smallSum (K j) (δ j) s a -
          angleCentre (smallIntensity (K j) (δ j))) ^ k
          ∂(poissonDirichletOne : Measure LengthSequence)) : ℂ) -
        iteratedDeriv k (fun z => Complex.exp (jumpExponent B z)) 0‖ < ε := by
  have hl := derivatives_tendsto (fun j => entire_mgf (poisson_exp_set (K j) (δ j)))
    (fun R _ => smallPoissonMGFLimit K δ B hK hB _ (isCompact_closedBall _ _)) k
  simp only [mgf_derivative_zero (poisson_exp_set _ _)] at hl
  have h := (tendsto_const_nhds (x := (k : ℝ))).mul hδ
  simp only [mul_zero] at h
  filter_upwards [h.eventually_lt_const hα, Metric.tendsto_nhds.mp hl ε hε] with j hj hlim s hs
  simp only [← Complex.ofReal_sub, ← Complex.ofReal_pow, integral_complex_ofReal]
  rw [smallPartMoments (hK j) (δ j) α s k (hδpos j) hα hs hj k le_rfl, ← dist_eq_norm]
  exact hlim

private theorem entire_taylor {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ) :
    HasSum (fun k => (k ! : ℂ)⁻¹ * z ^ k * iteratedDeriv k f 0) (f z) := by
  let p := FormalMultilinearSeries.ofScalars ℂ
    (fun k => iteratedDeriv k f 0 / (k ! : ℂ))
  have h := hf.hasFPowerSeriesOnBall 0 (R := 1) (by simp)
  have hp : HasFPowerSeriesOnBall f p 0 ∞ := by
    have he := HasFPowerSeriesAt.eq_formalMultilinearSeries h.hasFPowerSeriesAt (hf.analyticAt 0).hasFPowerSeriesAt
    rwa [he] at h
  simpa [p, FormalMultilinearSeries.ofScalars_apply_eq, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]
    using hp.hasSum (y := z) (by simp)

private theorem charFun_taylor_bound (μ : Measure ℝ) [IsFiniteMeasure μ]
    (t : ℝ) (n : ℕ) (heven : Even (n + 1)) (hp : MemLp id (n + 1 : ℕ) μ) :
    ‖charFun μ t - ∑ k ∈ Finset.range (n + 1),
      (k ! : ℂ)⁻¹ * ((t : ℂ) * Complex.I) ^ k * (∫ x : ℝ, x ^ k ∂μ : ℝ)‖ ≤
      (|t| ^ (n + 1) / n !) * ‖((∫ x : ℝ, x ^ (n + 1) ∂μ : ℝ) : ℂ)‖ := by
  by_cases ht : t = 0
  · subst t
    simp [Finset.sum_range_succ']
  have hdiff := contDiff_charFun hp
  have hU := uniqueDiffOn_uIcc (Ne.symm ht)
  have hwithin (k : ℕ) (hk : k ≤ n + 1) (x : ℝ) (hx : x ∈ uIcc 0 t) :
      iteratedDerivWithin k (charFun μ) (uIcc 0 t) x = iteratedDeriv k (charFun μ) x :=
    iteratedDerivWithin_eq_iteratedDeriv hU
      (hdiff.contDiffAt.of_le (by exact_mod_cast hk)) hx
  have hpoly : taylorWithinEval (charFun μ) n (uIcc 0 t) 0 t =
      taylorWithinEval (charFun μ) n univ 0 t := by
    simp only [taylor_within_apply, iteratedDerivWithin_univ]
    apply Finset.sum_congr rfl
    intro k hk
    rw [hwithin k (Finset.mem_range.mp hk).le _ (left_mem_uIcc)]
  rw [← taylorWithinEval_charFun_zero (hp.mono_exponent (by exact_mod_cast Nat.le_succ n)) t,
    ← hpoly, taylor_integral_remainder hdiff.contDiffOn]
  have hnonneg (x : ℝ) : 0 ≤ x ^ (n + 1) := heven.pow_nonneg _
  have hnorm (x : ℝ) :
      ‖iteratedDeriv (n + 1) (charFun μ) x‖ ≤ ∫ y : ℝ, y ^ (n + 1) ∂μ := by
    rw [iteratedDeriv_charFun hp, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    simp [Complex.norm_exp, pow_abs, abs_of_nonneg (hnonneg _)]
  have hh : 0 ≤ ∫ x : ℝ, x ^ (n + 1) ∂μ := integral_nonneg hnonneg
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hh, pow_succ]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := (|t| ^ n / n !) * ∫ x : ℝ, x ^ (n + 1) ∂μ) ?_).trans_eq ?_
  · intro x hx
    rw [hwithin _ le_rfl _ (uIoc_subset_uIcc hx), norm_smul, Real.norm_eq_abs,
      abs_div, abs_pow, Nat.abs_cast]
    have habs : |t - x| ≤ |t| := by
      rcases le_total 0 t with h | h
      · rw [uIoc_of_le h] at hx
        rw [abs_of_nonneg h, abs_of_nonneg (sub_nonneg.mpr hx.2)]
        linarith [hx.1]
      · rw [uIoc_of_ge h] at hx
        rw [abs_of_nonpos h, abs_of_nonpos (sub_nonpos.mpr hx.1.le)]
        linarith [hx.2]
    exact mul_le_mul (by gcongr) (hnorm x) (norm_nonneg _) (by positivity)
  · rw [sub_zero]
    ring

/-- The even Taylor bound for a family of measures whose moments have an
entire limiting exponential moment. -/
private theorem charFun_tendsto_of_moments {ι : Type*} {l : Filter ι}
    (μ : ι → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)]
    (hp : ∀ i (k : ℕ), MemLp id k (μ i))
    {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hm : ∀ k : ℕ, Tendsto (fun i => ((∫ x : ℝ, x ^ k ∂μ i : ℝ) : ℂ)) l
      (𝓝 (iteratedDeriv k f 0))) (t : ℝ) :
    Tendsto (fun i => charFun (μ i) t) l (𝓝 (f ((t : ℂ) * Complex.I))) := by
  let z : ℂ := (t : ℂ) * Complex.I
  let a (k : ℕ) (w : ℂ) := (k ! : ℂ)⁻¹ * w ^ k
  let m (k : ℕ) (i : ι) : ℂ := (∫ x : ℝ, x ^ k ∂μ i : ℝ)
  let d (k : ℕ) := iteratedDeriv k f 0
  have hseries (w : ℂ) : HasSum (fun k => a k w * d k) (f w) := entire_taylor hf w
  have hpartial := (hseries z).tendsto_sum_nat
  have hterms := (hseries (2 * z)).summable.tendsto_atTop_zero.norm
  rw [norm_zero] at hterms
  have hnormz : ‖z‖ = |t| := by simp [z, Real.norm_eq_abs]
  -- Evaluating the entire series at twice the argument absorbs the extra
  -- factor from using a constant bound on the Taylor remainder integrand.
  have hbound (n : ℕ) :
      (|t| ^ (n + 1) / n !) * ‖d (n + 1)‖ ≤ ‖a (n + 1) (2 * z) * d (n + 1)‖ := by
    simp only [a, norm_mul, norm_inv, Complex.norm_natCast, norm_pow, Complex.norm_ofNat,
      hnormz, mul_pow, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    have hh : (n : ℝ) + 1 ≤ (2 : ℝ) ^ (n + 1) := by
      exact_mod_cast (n + 1).lt_two_pow_self.le
    rw [← div_eq_inv_mul, ← Nat.cast_succ (R := ℂ), Complex.norm_natCast, Nat.cast_succ]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [le_div_iff₀ (by positivity)]
    calc
      _ = ((n : ℝ) + 1) * |t| ^ (n + 1) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hh (by positivity)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp <|
    (Metric.tendsto_nhds.mp hpartial (ε / 3) (by positivity)).and
      (hterms.eventually_lt_const (by positivity : 0 < ε / 6))
  let n := 2 * N + 1
  have heven : Even (n + 1) := ⟨N + 1, by dsimp [n]; omega⟩
  obtain ⟨hpoly, hterm⟩ := hN (n + 1) (by dsimp [n]; omega)
  have hsum : Tendsto (fun i => ∑ k ∈ Finset.range (n + 1), a k z * m k i) l
      (𝓝 (∑ k ∈ Finset.range (n + 1), a k z * d k)) :=
    tendsto_finsetSum _ fun k _ => tendsto_const_nhds.mul (hm k)
  let C := |t| ^ (n + 1) / (n ! : ℝ)
  have hCm : Tendsto (fun i => C * ‖m (n + 1) i‖) l (𝓝 (C * ‖d (n + 1)‖)) :=
    tendsto_const_nhds.mul (hm (n + 1)).norm
  have hsmall : C * ‖d (n + 1)‖ < ε / 3 := by
    have := (hbound n).trans_lt hterm
    dsimp [C]
    linarith
  filter_upwards [Metric.tendsto_nhds.mp hsum (ε / 3) (by positivity),
    hCm.eventually_lt_const hsmall] with i hi hi'
  have hr := charFun_taylor_bound (μ i) t n heven (hp i (n + 1))
  change ‖charFun (μ i) t - ∑ k ∈ Finset.range (n + 1), a k z * m k i‖ ≤
    C * ‖m (n + 1) i‖ at hr
  rw [dist_eq_norm] at hi hpoly ⊢
  have htri := norm_sub_le_norm_sub_add_norm_sub
    (charFun (μ i) t) (∑ k ∈ Finset.range (n + 1), a k z * m k i) (f z)
  have htri' := norm_sub_le_norm_sub_add_norm_sub
    (∑ k ∈ Finset.range (n + 1), a k z * m k i)
    (∑ k ∈ Finset.range (n + 1), a k z * d k) (f z)
  change ‖charFun (μ i) t - f z‖ < ε
  linarith

private theorem charFun_uniform_of_moments {P : Type*} (A : ℕ → P → Prop)
    (μ : ℕ → P → Measure ℝ) [∀ j p, IsFiniteMeasure (μ j p)]
    (hp : ∀ j p, A j p → ∀ k : ℕ, MemLp id k (μ j p))
    {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hm : ∀ (k : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ j in atTop, ∀ p, A j p →
      ‖((∫ x : ℝ, x ^ k ∂μ j p : ℝ) : ℂ) - iteratedDeriv k f 0‖ < ε)
    (t ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ p, A j p →
      ‖charFun (μ j p) t - f ((t : ℂ) * Complex.I)‖ < ε := by
  let D := {q : ℕ × P // A q.1 q.2}
  let l : Filter D := comap (fun q : D => q.val.1) atTop
  have hl (k : ℕ) : Tendsto (fun q : D => ((∫ x : ℝ, x ^ k ∂μ q.val.1 q.val.2 : ℝ) : ℂ))
      l (𝓝 (iteratedDeriv k f 0)) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    simp only [l, eventually_comap]
    filter_upwards [hm k η hη] with j hj q hq
    rw [dist_eq_norm, hq]
    exact hj q.val.2 (hq ▸ q.property)
  have h := Metric.tendsto_nhds.mp (charFun_tendsto_of_moments
    (fun q : D => μ q.val.1 q.val.2) (fun q => hp _ _ q.property) hf hl t) ε hε
  simp only [l, eventually_comap] at h
  filter_upwards [h] with j hj p hap
  simpa only [dist_eq_norm] using hj ⟨(j, p), hap⟩ rfl

private def empiricalSum (N : ShiftSpec.Positive) (g : ShiftSpec.Phase)
    (δ : ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ smallPrimes N δ, primeAngle g p * ((if p ∣ n + 1 then 1 else 0) - (p : ℝ)⁻¹)

private def empiricalRealLaw (N M : ShiftSpec.Positive) (g : ShiftSpec.Phase)
    (δ : ℝ) : Measure ℝ :=
  (weightedMeasure (fun _ : Fin (M : ℕ) => ((M : ℕ) : ℝ)⁻¹)).map
    (fun n => empiricalSum N g δ n.val)

private instance empiricalRealLaw_finite (N M : ShiftSpec.Positive) (g : ShiftSpec.Phase)
    (δ : ℝ) : IsFiniteMeasure (empiricalRealLaw N M g δ) :=
  Measure.isFiniteMeasure_map _ _

private theorem integral_empiricalRealLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (N M : ShiftSpec.Positive) (g : ShiftSpec.Phase) (δ : ℝ)
    {f : ℝ → E} (hf : Continuous f) :
    ∫ x, f x ∂empiricalRealLaw N M g δ =
      ((M : ℕ) : ℝ)⁻¹ • ∑ n ∈ Finset.range (M : ℕ), f (empiricalSum N g δ n) := by
  rw [empiricalRealLaw, integral_map Measurable.of_discrete.aemeasurable
    hf.aestronglyMeasurable, integral_weightedMeasure _ (fun _ => by positivity),
    ← Finset.smul_sum, Fin.sum_univ_eq_sum_range (fun n => f (empiricalSum N g δ n))]

private theorem empiricalRealLaw_memLp (N M : ShiftSpec.Positive) (g : ShiftSpec.Phase)
    (δ : ℝ) (k : ℕ) : MemLp id k (empiricalRealLaw N M g δ) := by
  rw [empiricalRealLaw, memLp_map_measure_iff continuous_id.aestronglyMeasurable
    Measurable.of_discrete.aemeasurable]
  exact MemLp.of_discrete

private theorem empiricalRealLaw_charFun (N M : ShiftSpec.Positive) (g : ShiftSpec.Phase)
    (δ : ℝ) (b : ℤ) :
    charFun (empiricalRealLaw N M g δ) (b : ℝ) = empiricalFourier N M g δ b := by
  rw [charFun_apply_real, integral_empiricalRealLaw N M g δ (by fun_prop)]
  simp [empiricalFourier, empiricalSum, Complex.real_smul, div_eq_mul_inv, mul_comm, mul_assoc]

private theorem entire_jumpMGF (B : JumpMeasure) :
    Differentiable ℂ (fun z => Complex.exp (jumpExponent B z)) :=
  Complex.differentiable_exp.comp (jumpExponentEntire B)

theorem primeSmallRangeLimits : SmallFourierSpec.primeSmallRangeLimits := by
  intro N g δ B hN hpoint henergy hanti hδpos hδ hB α hα
  have hm := prime_moment_limit N g δ B hN hpoint henergy hanti hδpos hδ hB hα
  refine ⟨hm, ?_⟩
  intro J hJ b ε hε
  have h := charFun_uniform_of_moments
    (fun j (M : ShiftSpec.Positive) => ((N j : ℕ) : ℝ) ^ α ≤ (M : ℕ) ∧ M ≤ N j)
    (fun j M => empiricalRealLaw (N j) M (g j) (δ j))
    (fun j M _ => empiricalRealLaw_memLp (N j) M (g j) (δ j)) (entire_jumpMGF B) ?_
    (b : ℝ) ε hε
  · filter_upwards [h] with j hj M hM hMN
    simpa only [empiricalRealLaw_charFun, Complex.ofReal_intCast, mul_comm (b : ℂ) Complex.I,
      ← hJ b] using hj M ⟨hM, hMN⟩
  · intro k η hη
    filter_upwards [hm k η hη] with j hj M hM
    rw [integral_empiricalRealLaw _ _ _ _ (by fun_prop)]
    simpa [empiricalMoment, empiricalSum, smul_eq_mul, div_eq_mul_inv, mul_comm] using
      hj M hM.1 hM.2

open private angularCell measurableAngularCell smallMark_step principalAngle_one_coe
  smallAngles_ne_zero smallSum_eq_counts from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.SmallPartMoments

private def centeredPartSum (K : PartSize → Circle) (δ s : ℝ) (a : LengthSequence) : ℝ :=
  smallSum K δ s a - angleCentre (smallIntensity K δ)

private theorem centeredPartSum_measurable {K : PartSize → Circle} (hK : IsIntervalStepMark K)
    (δ : ℝ) {s : ℝ} (hs : 0 < s) : Measurable (centeredPartSum K δ s) := by
  have hc (u : smallAngles K δ) :
      Measurable (fun a : LengthSequence => {i : ℕ | s * a i ∈ angularCell u}.ncard) := by
    apply measurable_ncard.comp
    apply measurable_set_iff.mpr
    intro i
    exact measurable_mem.mpr ((measurable_const.mul
      (lp.lipschitzWith_one_eval 1 i).continuous.measurable) (measurableAngularCell hK u))
  unfold centeredPartSum
  simp_rw [smallSum_eq_counts hK hs]
  refine (Finset.measurable_sum _ fun u _ => measurable_const.mul ?_).sub_const _
  exact (Measurable.of_discrete : Measurable (fun n : ℕ => (n : ℝ))).comp (hc u)

private def partRealLaw (K : PartSize → Circle) (δ s : ℝ) : Measure ℝ :=
  (poissonDirichletOne : Measure LengthSequence).map (centeredPartSum K δ s)

private instance partRealLaw_finite (K : PartSize → Circle) (δ s : ℝ) :
    IsFiniteMeasure (partRealLaw K δ s) :=
  Measure.isFiniteMeasure_map _ _

private theorem partRealLaw_memLp {K : PartSize → Circle} (hK : IsIntervalStepMark K)
    (δ : ℝ) {s : ℝ} (hs : 0 < s) (k : ℕ) : MemLp id k (partRealLaw K δ s) := by
  classical
  rw [partRealLaw, memLp_map_measure_iff continuous_id.aestronglyMeasurable
    (centeredPartSum_measurable hK δ hs).aemeasurable]
  obtain ⟨ε, hε, hz⟩ := (smallMark_step hK δ).2
  let C := ∑ u : smallAngles K δ, ‖((u : Angle) : ℝ)‖ * (s / ε)
  refine MemLp.of_bound (centeredPartSum_measurable hK δ hs).aestronglyMeasurable
    (C + ‖angleCentre (smallIntensity K δ)‖) ?_
  filter_upwards [poissonDirichletOneParts] with a ha
  have hcount (u : smallAngles K δ) :
      ({i : ℕ | s * a i ∈ angularCell u}.ncard : ℝ) ≤ s / ε := by
    let A := {i : ℕ | s * a i ∈ angularCell u}
    have haε (i : ℕ) (hi : i ∈ A) : ε / s ≤ a i := by
      rw [div_le_iff₀ hs, mul_comm]
      by_contra! hn
      have heq : principalAngle (NoiseSpec.extendMark (smallMark K δ) (s * a i)) =
          principalAngle 1 := by
        unfold NoiseSpec.extendMark
        split
        · exact congrArg principalAngle (hz _ hn.le)
        · rfl
      have he : principalAngle (NoiseSpec.extendMark (smallMark K δ) (s * a i)) = (u : Angle) := hi
      exact smallAngles_ne_zero u.property (by rw [← he, heq, principalAngle_one_coe])
    rcases A.finite_or_infinite with hA | hA
    · change (A.ncard : ℝ) ≤ s / ε
      have hle : (A.ncard : ℝ) * (ε / s) ≤ 1 := calc
        _ = ∑ _i ∈ hA.toFinset, ε / s := by simp [ncard_eq_toFinset_card A hA]
        _ ≤ ∑ i ∈ hA.toFinset, a i :=
          Finset.sum_le_sum fun i hi => haε i (hA.mem_toFinset.mp hi)
        _ ≤ 1 := ha.2 ▸
          (Memℓp.summable_of_one a.property).sum_le_tsum hA.toFinset
            (fun i _ => (ha.1 i).1.le)
      apply (le_div_iff₀ hε).mpr
      have hh := (div_le_iff₀ hs).mp (show (A.ncard : ℝ) * ε / s ≤ 1 by
        rwa [mul_div_assoc])
      simpa using hh
    · change (A.ncard : ℝ) ≤ s / ε
      rw [hA.ncard]
      simpa only [Nat.cast_zero] using div_nonneg hs.le hε.le
  change ‖centeredPartSum K δ s a‖ ≤ _
  unfold centeredPartSum
  refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
  rw [smallSum_eq_counts hK hs]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
  rw [norm_mul, Real.norm_natCast]
  exact mul_le_mul_of_nonneg_left (hcount u) (norm_nonneg _)

private theorem integral_partRealLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {K : PartSize → Circle} (hK : IsIntervalStepMark K) (δ : ℝ)
    {s : ℝ} (hs : 0 < s) {f : ℝ → E} (hf : Continuous f) :
    ∫ x, f x ∂partRealLaw K δ s =
      ∫ a, f (centeredPartSum K δ s a) ∂(poissonDirichletOne : Measure LengthSequence) :=
  integral_map (centeredPartSum_measurable hK δ hs).aemeasurable hf.aestronglyMeasurable

theorem partSmallRangeLimits : SmallFourierSpec.partSmallRangeLimits := by
  intro K δ B hK _ hδpos hδ hB α hα
  have hm := part_moment_limit K δ B hK hδpos hδ hB hα
  refine ⟨hm, ?_⟩
  intro J hJ b ε hε
  have h := charFun_uniform_of_moments
    (fun _ s => s ∈ Icc α 1) (fun j s => partRealLaw (K j) (δ j) s)
    (fun j _ hs => partRealLaw_memLp (hK j) (δ j) (hα.trans_le hs.1))
    (entire_jumpMGF B) ?_ (b : ℝ) ε hε
  · filter_upwards [h] with j hj s hs
    specialize hj s hs
    rw [charFun_apply_real, integral_partRealLaw (hK j) _ (hα.trans_le hs.1) (by fun_prop)] at hj
    simpa [smallPartFourier, centeredPartSum, Complex.ofReal_intCast,
      ← hJ b, mul_comm, mul_left_comm, mul_assoc] using hj
  · intro k η hη
    filter_upwards [hm k η hη] with j hj s hs
    rw [integral_partRealLaw (hK j) _ (hα.trans_le hs.1) (by fun_prop)]
    simpa [centeredPartSum, ← Complex.ofReal_sub, ← Complex.ofReal_pow, integral_complex_ofReal]
      using hj s hs

end

end ComplexShiftLimits

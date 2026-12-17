import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.MomentLimit
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.Probability.Moments.MGFAnalytic

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology RealInnerProductSpace BigOperators NNReal Interval

namespace ArithmeticShiftLaws

private theorem countVector_closedEmbedding {ι κ : Type*} [Fintype ι] [Fintype κ] :
    Topology.IsClosedEmbedding
      (countVectorEmbedding : (ι → ℝ) × (κ → ℕ) → EuclideanSpace ℝ (ι ⊕ κ)) := by
  have h : Topology.IsClosedEmbedding
      (Prod.map (id : (ι → ℝ) → (ι → ℝ)) (fun x : κ → ℕ => fun j => (x j : ℝ))) :=
    Topology.IsClosedEmbedding.id.prodMap
      (Topology.IsClosedEmbedding.piMap fun _ => Nat.isClosedEmbedding_coe_real)
  exact (PiLp.homeomorph 2 (fun _ : ι ⊕ κ => ℝ)).symm.isClosedEmbedding.comp
    (Homeomorph.sumArrowHomeomorphProdArrow.symm.isClosedEmbedding.comp h)

private theorem integrable_poisson_exp (θ : ℝ≥0) (s : ℝ) :
    Integrable (fun n : ℕ => Real.exp (s * n)) (poissonMeasure θ) := by
  rw [integrable_poissonMeasure_iff]
  convert (Real.summable_pow_div_factorial ((θ : ℝ) * Real.exp s)).mul_left
    (Real.exp (-(θ : ℝ))) using 1
  ext n
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_comm s (n : ℝ), Real.exp_nat_mul, mul_pow]
  ring

private theorem countVector_inner {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : EuclideanSpace ℝ (ι ⊕ κ)) (x : (ι → ℝ) × (κ → ℕ)) :
    ⟪a, countVectorEmbedding x⟫ =
      (∑ i, a (Sum.inl i) * x.1 i) + ∑ j, a (Sum.inr j) * (x.2 j : ℝ) := by
  simp [PiLp.inner_apply, countVectorEmbedding, Fintype.sum_sum_type, mul_comm]

private theorem mixed_exp_linear {ι κ : Type*} [Fintype ι] [Fintype κ] (θ : ℝ≥0)
    (a : EuclideanSpace ℝ (ι ⊕ κ)) (s : ℝ) :
    Integrable (fun x => Real.exp (s * ⟪a, countVectorEmbedding x⟫))
      (gaussianPoissonTarget ι κ θ : Measure _) := by
  simp only [countVector_inner, mul_add, Finset.mul_sum, ← mul_assoc, Real.exp_add,
    Real.exp_sum, gaussianPoissonTarget, ProbabilityMeasure.coe_mk]
  exact (Integrable.fintype_prod fun _ => integrable_exp_mul_gaussianReal _).mul_prod
    (Integrable.fintype_prod fun _ => integrable_poisson_exp θ _)

theorem mixedExponentialIntegrability : MomentLimitSpec.mixedExponentialIntegrability := by
  intro ι κ _ _ θ a t
  exact integrable_exp_mul_abs (mixed_exp_linear θ a t) (mixed_exp_linear θ a (-t))

private theorem even_remainder_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {V : Ω → ℝ} (hV : Measurable V) (t : ℝ)
    (h : Integrable (fun x => Real.exp (|t| * |V x|)) μ) :
    Tendsto (fun r : ℕ => |t| ^ (2 * r) * (∫ x, V x ^ (2 * r) ∂μ) /
      ((2 * r).factorial : ℝ)) atTop (𝓝 0) := by
  have eq (r : ℕ) : |t| ^ (2 * r) * (∫ x, V x ^ (2 * r) ∂μ) /
        ((2 * r).factorial : ℝ) =
      ∫ x, (|t| * |V x|) ^ (2 * r) / ((2 * r).factorial : ℝ) ∂μ := by
    simp only [mul_pow, pow_abs_two_mul, integral_div, integral_const_mul]
  simp_rw [eq]
  rw [← integral_zero Ω ℝ]
  refine tendsto_integral_of_dominated_convergence (f := fun _ => 0) (fun x => Real.exp (|t| * |V x|)) ?_ h ?_ ?_
  · intro n
    fun_prop
  · intro n
    exact ae_of_all _ fun x => by
      change ‖(|t| * |V x|) ^ (2 * n) / ((2 * n).factorial : ℝ)‖ ≤ _
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact Real.pow_div_factorial_le_exp (x := |t| * |V x|) (by positivity) _
  · exact ae_of_all _ fun x =>
      (Real.summable_pow_div_factorial (|t| * |V x|)).tendsto_atTop_zero.comp
        (tendsto_id.const_mul_atTop' (by decide : 0 < (2 : ℕ)))

theorem mixedEvenRemainder : MomentLimitSpec.mixedEvenRemainder := by
  intro ι κ _ _ θ a t
  apply even_remainder_tendsto _ t (mixedExponentialIntegrability θ a |t|)
  exact (continuous_const.inner (countVector_closedEmbedding (ι := ι) (κ := κ)).continuous).measurable


/-- Taylor's integral formula on the segment from zero to (iu). -/
private theorem exp_imag_remainder (u : ℝ) (n : ℕ) :
    ‖Complex.exp ((u : ℂ) * Complex.I) -
      ∑ k ∈ Finset.range n, ((u : ℂ) * Complex.I) ^ k / (k.factorial : ℂ)‖
      ≤ |u| ^ n / (n.factorial : ℝ) := by
  cases n with
  | zero => simp [Complex.norm_exp_ofReal_mul_I]
  | succ n =>
    let z : ℂ := (u : ℂ) * Complex.I
    let f : ℝ → ℂ := fun s => Complex.exp ((s : ℂ) * z)
    have hd : ContDiff ℝ ⊤ f := by
      change ContDiff ℝ ⊤ (fun s => Complex.exp (Complex.ofRealCLM s * z))
      fun_prop
    have hder (k : ℕ) (s : ℝ) : iteratedDeriv k f s = z ^ k * f s := by
      induction k generalizing s with
      | zero => simp
      | succ k ih =>
        rw [iteratedDeriv_succ, funext (ih), pow_succ]
        have h := (((hasDerivAt_id s).ofReal_comp.mul_const z).cexp.const_mul (z ^ k)).deriv
        simpa [f, mul_assoc, mul_left_comm, mul_comm] using h
    have hu : Set.uIcc (0 : ℝ) 1 = Set.Icc 0 1 := uIcc_of_le zero_le_one
    have hwithin (k : ℕ) (s : ℝ) (hs : s ∈ Set.Icc 0 1) :
        iteratedDerivWithin k f (Set.Icc 0 1) s = z ^ k * f s := by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
        (hd.contDiffAt.of_le (by simp)) hs, hder]
    have hpoly : taylorWithinEval f n (Set.Icc 0 1) 0 1 =
        ∑ k ∈ Finset.range (n + 1), z ^ k / (k.factorial : ℂ) := by
      rw [taylor_within_apply]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [hwithin _ _ (by simp)]
      simp [f, Complex.real_smul, div_eq_mul_inv, mul_comm]
    have ht := taylor_integral_remainder (f := f) (x₀ := 0) (x := 1) (n := n)
      (hd.of_le (by simp)).contDiffOn
    rw [hu, hpoly] at ht
    change ‖Complex.exp z - _‖ ≤ _
    rw [show Complex.exp z = f 1 by simp [f], ht]
    let g : ℝ → ℂ := fun s => ((1 - s) ^ n / (n.factorial : ℝ)) • (z ^ (n + 1) * f s)
    rw [intervalIntegral.integral_congr (g := g) (fun s hs => by rw [hu] at hs; simp [g, hwithin _ _ hs])]
    have hnorm (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
        ‖g s‖ = (1 - s) ^ n * (|u| ^ (n + 1) / (n.factorial : ℝ)) := by
      have hz : ‖z‖ = |u| := by simp [z, Real.norm_eq_abs]
      have hf : ‖f s‖ = 1 := by
        have hs' : f s = Complex.exp (((s * u : ℝ) : ℂ) * Complex.I) := by
          simp [f, z, mul_assoc]
        rw [hs']
        exact Complex.norm_exp_ofReal_mul_I _
      dsimp [g]
      rw [norm_mul, Complex.norm_real, norm_mul, norm_pow, hz, hf, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (pow_nonneg (sub_nonneg.mpr hs.2) _) (by positivity))]
      ring
    refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
    rw [intervalIntegral.integral_congr (g := fun s => (1 - s) ^ n *
      (|u| ^ (n + 1) / (n.factorial : ℝ))) (fun s hs => hnorm s (hu ▸ hs)),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_comp_sub_left
        (fun s : ℝ => s ^ n) 1, integral_pow]
    simp [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add]
    field_simp
    exact le_rfl

private noncomputable def momentPolynomial {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (V : Ω → ℝ) (t : ℝ) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range n, ((t : ℂ) * Complex.I) ^ k / (k.factorial : ℂ) *
    Complex.ofReal (∫ x, V x ^ k ∂μ)

private theorem integrated_remainder {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {V : Ω → ℝ} (hV : Measurable V)
    (hpow : ∀ k : ℕ, Integrable (fun x => V x ^ k) μ) (t : ℝ) (r : ℕ) :
    ‖(∫ x, Complex.exp (((t * V x : ℝ) : ℂ) * Complex.I) ∂μ) -
        momentPolynomial μ V t (2 * r)‖ ≤
      |t| ^ (2 * r) * (∫ x, V x ^ (2 * r) ∂μ) / ((2 * r).factorial : ℝ) := by
  let e : Ω → ℂ := fun x => Complex.exp (((t * V x : ℝ) : ℂ) * Complex.I)
  let p : ℕ → Ω → ℂ := fun k x =>
    ((t : ℂ) * Complex.I) ^ k / (k.factorial : ℂ) * Complex.ofReal (V x ^ k)
  have he : Integrable e μ :=
    (integrable_const (1 : ℝ)).mono' (by dsimp [e]; fun_prop)
      (ae_of_all _ fun x => (Complex.norm_exp_ofReal_mul_I _).le)
  have hp (k : ℕ) : Integrable (p k) μ := (hpow k).ofReal.const_mul _
  have hs : Integrable (fun x => ∑ k ∈ Finset.range (2 * r), p k x) μ :=
    integrable_finsetSum _ (fun k _ => hp k)
  have hpoly : momentPolynomial μ V t (2 * r) =
      ∫ x, ∑ k ∈ Finset.range (2 * r), p k x ∂μ := by
    rw [integral_finsetSum _ (fun k _ => hp k)]
    simp only [momentPolynomial, p, integral_const_mul, integral_complex_ofReal]
  rw [hpoly, ← integral_sub he hs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hb : Integrable (fun x => |t| ^ (2 * r) * V x ^ (2 * r) /
        ((2 * r).factorial : ℝ)) μ :=
    ((hpow _).const_mul _).div_const _
  calc
    _ ≤ ∫ x, |t| ^ (2 * r) * V x ^ (2 * r) / ((2 * r).factorial : ℝ) ∂μ := by
      apply integral_mono (he.sub hs).norm hb
      intro x
      have hsum : (∑ k ∈ Finset.range (2 * r), p k x) =
          ∑ k ∈ Finset.range (2 * r), (((t * V x : ℝ) : ℂ) * Complex.I) ^ k /
            (k.factorial : ℂ) := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        dsimp [p]
        push_cast
        ring
      change ‖e x - ∑ k ∈ Finset.range (2 * r), p k x‖ ≤
        |t| ^ (2 * r) * V x ^ (2 * r) / ((2 * r).factorial : ℝ)
      rw [hsum, ← pow_abs_two_mul (V x), ← mul_pow, ← abs_mul]
      exact exp_imag_remainder (t * V x) (2 * r)
    _ = _ := by rw [integral_div, integral_const_mul]

private theorem integrable_powers_of_exp {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {V : Ω → ℝ} (hV : Measurable V)
    (h : Integrable (fun x => Real.exp (|V x|)) μ) (k : ℕ) :
    Integrable (fun x => V x ^ k) μ := by
  refine (h.const_mul (k.factorial : ℝ)).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  have hle := Real.pow_div_factorial_le_exp (x := |V x|) (abs_nonneg (V x)) k
  rw [div_le_iff₀ (by positivity)] at hle
  simpa [Real.norm_eq_abs, abs_pow, mul_comm] using hle

/-- The finite Taylor polynomials converge coefficientwise. Their integrated even
remainders can be made arbitrarily small by increasing the fixed truncation order. -/
private theorem fourier_tendsto_of_moments {Ω : Type*} [MeasurableSpace Ω]
    (μ : ℕ → Measure Ω) (ν : Measure Ω) [∀ n, IsFiniteMeasure (μ n)] [IsFiniteMeasure ν]
    {V : Ω → ℝ} (hV : Measurable V)
    (hp : ∀ n (k : ℕ), Integrable (fun x => V x ^ k) (μ n))
    (hm : ∀ k : ℕ, Tendsto (fun n => ∫ x, V x ^ k ∂μ n) atTop (𝓝 (∫ x, V x ^ k ∂ν)))
    (he : ∀ t : ℝ, Integrable (fun x => Real.exp (t * |V x|)) ν) (t : ℝ) :
    Tendsto (fun n => ∫ x, Complex.exp (((t * V x : ℝ) : ℂ) * Complex.I) ∂μ n)
      atTop (𝓝 (∫ x, Complex.exp (((t * V x : ℝ) : ℂ) * Complex.I) ∂ν)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let R (m : Measure Ω) (r : ℕ) : ℝ :=
    |t| ^ (2 * r) * (∫ x, V x ^ (2 * r) ∂m) / ((2 * r).factorial : ℝ)
  obtain ⟨r, hr⟩ := ((even_remainder_tendsto hV t (he |t|)).eventually_lt_const
    (by positivity : 0 < ε / 3)).exists
  have hR : Tendsto (fun n => R (μ n) r) atTop (𝓝 (R ν r)) :=
    (tendsto_const_nhds.mul (hm (2 * r))).div_const _
  have hP : Tendsto (fun n => momentPolynomial (μ n) V t (2 * r)) atTop
      (𝓝 (momentPolynomial ν V t (2 * r))) := by
    unfold momentPolynomial
    refine tendsto_finsetSum _ (fun k _ => ?_)
    have hc : Tendsto (fun n => Complex.ofReal (∫ x, V x ^ k ∂μ n)) atTop
        (𝓝 (Complex.ofReal (∫ x, V x ^ k ∂ν))) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp (hm k)
    exact tendsto_const_nhds.mul hc
  filter_upwards [hR.eventually_lt_const hr,
    Metric.tendsto_nhds.mp hP (ε / 3) (by positivity)] with n hn hpn
  rw [dist_eq_norm] at hpn ⊢
  have h₁ := integrated_remainder (μ n) hV (hp n) t r
  have h₂ := integrated_remainder ν hV
    (integrable_powers_of_exp hV (by simpa using he 1)) t r
  refine (norm_sub_le_norm_sub_add_norm_sub _ (momentPolynomial (μ n) V t (2 * r)) _).trans_lt ?_
  have htri := norm_sub_le_norm_sub_add_norm_sub (momentPolynomial (μ n) V t (2 * r))
    (momentPolynomial ν V t (2 * r))
    (∫ x, Complex.exp (((t * V x : ℝ) : ℂ) * Complex.I) ∂ν)
  rw [norm_sub_rev (momentPolynomial ν V t (2 * r))] at htri
  change R (μ n) r < ε / 3 at hn
  change R ν r < ε / 3 at hr
  change _ ≤ R (μ n) r at h₁
  change _ ≤ R ν r at h₂
  linarith

theorem gaussianPoissonMomentLimit : MomentLimitSpec.gaussianPoissonMomentLimit := by
  intro ι κ _ _ θ μ hp hm
  let ν := gaussianPoissonTarget ι κ θ
  let f : (ι → ℝ) × (κ → ℕ) → EuclideanSpace ℝ (ι ⊕ κ) := countVectorEmbedding
  have hf := countVector_closedEmbedding (ι := ι) (κ := κ)
  have hweak : Tendsto (fun n => (μ n).map f) atTop (𝓝 (ν.map f)) := by
    apply ProbabilityMeasure.tendsto_of_tendsto_charFun
    intro a
    have hchar (m : ProbabilityMeasure ((ι → ℝ) × (κ → ℕ))) :
        charFun (m.map f : Measure _) a =
        ∫ x, Complex.exp ((⟪a, f x⟫ : ℝ) * Complex.I) ∂(m : Measure _) := by
      rw [ProbabilityMeasure.toMeasure_map,
        charFun_apply, integral_map hf.continuous.measurable.aemeasurable (by fun_prop)]
      simp only [real_inner_comm a, f]
    simp only [hchar]
    simpa only [one_mul] using fourier_tendsto_of_moments
      (fun n => (μ n : Measure _)) (ν : Measure _)
      ((continuous_const.inner hf.continuous).measurable) (fun n => hp n a) (hm a)
      (mixedExponentialIntegrability θ a) 1
  rw [ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds]
  apply (FiniteMeasure.Topology.IsClosedEmbedding.isEmbedding_map_finiteMeasure f hf).tendsto_nhds_iff.mpr
  change Tendsto (fun n => ((μ n).map f).toFiniteMeasure) atTop (𝓝 (ν.map f).toFiniteMeasure)
  exact (ProbabilityMeasure.toFiniteMeasure_continuous.tendsto (ν.map f)).comp hweak


private theorem gaussian_even_moment (v : ℝ≥0) (r : ℕ) :
    (∫ x : ℝ, x ^ (2 * r) ∂gaussianReal 0 v) / ((2 * r).factorial : ℝ) =
      ((v : ℝ) / 2) ^ r / (r.factorial : ℝ) := by
  let F : ℝ → ℝ := fun t => Real.exp ((v : ℝ) * t ^ 2 / 2)
  have hm (n : ℕ) : (∫ x : ℝ, x ^ n ∂gaussianReal 0 v) = iteratedDeriv n F 0 := by
    have h := iteratedDeriv_mgf_zero (X := id) (μ := gaussianReal 0 v) (by simp) n
    simpa [mgf_id_gaussianReal, F] using h.symm
  have hF : ContDiff ℝ ⊤ F := by dsimp [F]; fun_prop
  have hd : deriv F = fun t => (v : ℝ) * (t * F t) := by
    ext t
    have h := (((hasDerivAt_id t).pow 2).const_mul (v : ℝ)).div_const 2
    change deriv F t = _
    have h' : HasDerivAt (fun x : ℝ => (v : ℝ) * x ^ 2 / 2) ((v : ℝ) * t) t := by
      convert h using 1 <;> simp [id]
      ring
    simpa [F, mul_assoc, mul_comm, mul_left_comm] using h'.exp.deriv
  have hrec (n : ℕ) :
      iteratedDeriv (n + 2) F 0 = (v : ℝ) * ((n + 1 : ℕ) : ℝ) * iteratedDeriv n F 0 := by
    rw [show n + 2 = (n + 1) + 1 by omega, iteratedDeriv_succ', hd,
      iteratedDeriv_const_mul_field, iteratedDeriv_fun_mul (by fun_prop)
        (hF.contDiffAt.of_le (by simp))]
    simp only [iteratedDeriv_fun_id_zero]
    rw [Finset.sum_eq_single 1]
    · simp [Nat.choose_one_right, mul_assoc]
    · intro i _ hi
      simp [hi]
    · intro h
      exact (h (Finset.mem_range.mpr (by omega))).elim
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show 2 * (r + 1) = 2 * r + 2 by omega, hm, hrec, ← hm,
      Nat.factorial_succ (2 * r + 1), Nat.factorial_succ (2 * r),
      pow_succ, Nat.factorial_succ r]
    push_cast
    have ih' := (div_eq_iff (by positivity : ((2 * r).factorial : ℝ) ≠ 0)).1 ih
    rw [ih']
    field_simp
    ring

theorem gaussianRemainder : MomentLimitSpec.gaussianRemainder := by
  intro v t r
  have he : Integrable (fun x : ℝ => Real.exp |x|) (gaussianReal 0 v) := by
    simpa using integrable_exp_mul_abs (X := id)
      (integrable_exp_mul_gaussianReal (μ := 0) (v := v) 1)
      (integrable_exp_mul_gaussianReal (μ := 0) (v := v) (-1))
  have h := integrated_remainder (gaussianReal 0 v) (V := id) measurable_id
    (integrable_powers_of_exp measurable_id he) t r
  have hb : |t| ^ (2 * r) * (∫ x : ℝ, x ^ (2 * r) ∂gaussianReal 0 v) /
      ((2 * r).factorial : ℝ) = (t ^ 2 * (v : ℝ) / 2) ^ r / (r.factorial : ℝ) := by
    rw [mul_div_assoc, gaussian_even_moment, pow_abs_two_mul, pow_mul, ← mul_div_assoc,
      ← mul_pow]
    congr 2
    ring
  simpa only [charFun_apply_real, Complex.ofReal_mul, id_eq, momentPolynomial,
    ← integral_complex_ofReal, Complex.ofReal_pow, hb] using h


/-- A linear combination of independent standard Gaussian coordinates is centered
Gaussian with variance equal to the sum of the squared coefficients. -/
theorem gaussianProjectionLaw {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    (Measure.pi (fun _ : ι => gaussianReal 0 1)).map
        (fun x => ∑ i, a i * x i) =
      gaussianReal 0 (∑ i, ((a i) ^ 2).toNNReal) := by
  have hmeas : Measurable (fun x : ι → ℝ => ∑ i, a i * x i) := by fun_prop
  apply Measure.ext_of_charFun
  funext t
  calc
    _ = ∏ i, charFun (gaussianReal 0 1) (t * a i) := by
      rw [charFun_apply_real, integral_map hmeas.aemeasurable (by fun_prop)]
      simp only [← Complex.ofReal_mul, Finset.mul_sum, ← mul_assoc, Complex.ofReal_sum,
        Finset.sum_mul, Complex.exp_sum, charFun_apply_real]
      simp only [Complex.ofReal_mul, mul_assoc]
      exact integral_fintype_prod_eq_prod
        (fun i (x : ℝ) => Complex.exp ((t : ℂ) * (a i * (x * Complex.I))))
    _ = _ := by
      simp only [charFun_gaussianReal, Complex.ofReal_zero, mul_zero, zero_mul, zero_sub,
        NNReal.coe_one, Complex.ofReal_one, one_mul, ← Complex.exp_sum]
      congr 1
      simp only [div_eq_mul_inv, Finset.sum_neg_distrib, ← Finset.sum_mul]
      congr 2
      change (∑ i, ((t * a i : ℝ) : ℂ) ^ 2) =
        Complex.ofReal ((∑ i, ((a i) ^ 2).toNNReal : ℝ≥0) : ℝ) * (t : ℂ) ^ 2
      rw [NNReal.coe_sum, Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Real.coe_toNNReal _ (sq_nonneg _)]
      push_cast
      ring

end ArithmeticShiftLaws

import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.NoiseData
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FourierTests
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.WeakCompact
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.JumpLaw
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.MeasureTheory.Function.SimpleFuncDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace ComplexShiftLimits

noncomputable section

private instance : CompactSpace Angle :=
  isCompact_iff_compactSpace.mp (isCompact_Icc (α := ℝ))

private theorem entirePowerSeries (c : ℕ → ℂ)
    (hc : ∀ r : ℝ≥0, Summable (fun n => ‖c n‖ * (r : ℝ) ^ n)) :
    Differentiable ℂ (fun z : ℂ => ∑' n, c n * z ^ n) := by
  let p := FormalMultilinearSeries.ofScalars ℂ c
  have hp : p.radius = ∞ := by
    apply p.radius_eq_top_of_summable_norm
    intro r
    simpa only [p, FormalMultilinearSeries.ofScalars_norm] using hc r
  intro z
  have hz : z ∈ Metric.eball (0 : ℂ) p.radius := by
    rw [hp]
    simp
  have hd : DifferentiableAt ℂ (FormalMultilinearSeries.ofScalarsSum c) z :=
    (p.analyticOnNhd z hz).differentiableAt
  simpa only [FormalMultilinearSeries.ofScalarsSum_eq_tsum, smul_eq_mul] using hd

private theorem factorialTailSummable (x : ℝ) (hx : 0 ≤ x) :
    Summable (fun n : ℕ => x ^ n / (Nat.factorial (n + 2) : ℝ)) := by
  refine (NormedSpace.expSeries_div_hasSum_exp x).summable.of_nonneg_of_le
    (fun _ => by positivity) fun n => ?_
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by exact_mod_cast Nat.factorial_le (by omega : n ≤ n + 2))

private def exponentialTail (w : ℂ) : ℂ :=
  ∑' n : ℕ, ((Nat.factorial (n + 2) : ℂ)⁻¹) * w ^ n

private theorem exponentialTail_entire : Differentiable ℂ exponentialTail := by
  apply entirePowerSeries
  intro r
  simpa only [norm_inv, Complex.norm_natCast, div_eq_inv_mul] using
    factorialTailSummable (r : ℝ) r.coe_nonneg

private theorem mul_exponentialTail (w : ℂ) :
    w ^ 2 * exponentialTail w = Complex.exp w - 1 - w := by
  have h := (NormedSpace.expSeries_div_hasSum_exp w).summable.sum_add_tsum_nat_add 2
  rw [(NormedSpace.expSeries_div_hasSum_exp w).tsum_eq, ← Complex.exp_eq_exp_ℂ] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one] at h
  rw [exponentialTail, ← tsum_mul_left]
  have he : (∑' n : ℕ, w ^ 2 * ((Nat.factorial (n + 2) : ℂ)⁻¹ * w ^ n)) =
      ∑' n : ℕ, w ^ (n + 2) / (Nat.factorial (n + 2) : ℂ) := by
    apply tsum_congr
    intro n
    rw [pow_add, div_eq_mul_inv]
    ring
  rw [he]
  linear_combination h

private theorem jumpIntegrand_eq_tail (z : ℂ) (θ : Angle) :
    jumpIntegrand z θ = z ^ 2 * exponentialTail (z * (θ : ℝ)) := by
  change NoiseDataSpec.jumpIntegrand z θ = _
  by_cases h : (θ : ℝ) = 0
  · rw [NoiseDataSpec.jumpIntegrand, ite_eq_left h, h]
    simp only [Complex.ofReal_zero, mul_zero, exponentialTail]
    rw [tsum_eq_single 0]
    · norm_num [Nat.factorial]
      ring
    · intro n hn
      simp [zero_pow hn]
  · rw [NoiseDataSpec.jumpIntegrand, ite_eq_right h, ← mul_exponentialTail, mul_pow]
    have hc : (↑(θ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h
    field_simp

theorem continuousJumpIntegrand (z : ℂ) : Continuous (jumpIntegrand z) := by
  have he : jumpIntegrand z = fun θ : Angle => z ^ 2 * exponentialTail (z * (θ : ℝ)) :=
    funext (jumpIntegrand_eq_tail z)
  rw [he]
  exact continuous_const.mul (exponentialTail_entire.continuous.comp (by fun_prop))

private theorem angle_norm_le (θ : Angle) : ‖(↑(θ : ℝ) : ℂ)‖ ≤ Real.pi := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
  exact θ.property

private theorem continuousJumpExponent (z : ℂ) :
    Continuous (fun B : JumpMeasure => jumpExponent B z) := by
  let f := BoundedContinuousFunction.mkOfCompact ⟨jumpIntegrand z, continuousJumpIntegrand z⟩
  refine continuous_iff_continuousAt.mpr fun B => ?_
  exact (FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp
    (tendsto_id : Tendsto id (𝓝 B) (𝓝 B)) f

theorem jumpExponentEntire : JumpLawSpec.jumpExponentEntire := by
  intro B
  let c (n : ℕ) : ℂ := ∫ θ : Angle, ((Nat.factorial (n + 2) : ℂ)⁻¹) *
    (↑(θ : ℝ) : ℂ) ^ n ∂(B : Measure Angle)
  let mass : ℝ := (B : Measure Angle).real univ
  have hbound (n : ℕ) (θ : Angle) :
      ‖((Nat.factorial (n + 2) : ℂ)⁻¹) * (↑(θ : ℝ) : ℂ) ^ n‖ ≤
        Real.pi ^ n / (Nat.factorial (n + 2) : ℝ) := by
    rw [norm_mul, norm_inv, Complex.norm_natCast, norm_pow, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (angle_norm_le θ) _) (by positivity)
  have hc (n : ℕ) : ‖c n‖ ≤ mass * (Real.pi ^ n / (Nat.factorial (n + 2) : ℝ)) :=
    by simpa only [c, mass, mul_comm] using
      norm_integral_le_of_norm_le_const (μ := (B : Measure Angle))
        (Eventually.of_forall (hbound n))
  have hmajor (r : ℝ) (hr : 0 ≤ r) :
      Summable (fun n : ℕ => mass * (Real.pi ^ n / (Nat.factorial (n + 2) : ℝ)) * r ^ n) := by
    simpa only [mul_pow, mul_div_assoc, mul_comm, mul_left_comm, mul_assoc, div_eq_mul_inv]
      using (factorialTailSummable (Real.pi * r) (mul_nonneg Real.pi_pos.le hr)).mul_left mass
  have hseries : Differentiable ℂ (fun z : ℂ => ∑' n, c n * z ^ n) := by
    refine entirePowerSeries c fun r => (hmajor r r.coe_nonneg).of_nonneg_of_le
      (fun _ => by positivity) fun n => ?_
    exact mul_le_mul_of_nonneg_right (hc n) (by positivity)
  have he : jumpExponent B = fun z : ℂ => z ^ 2 * ∑' n, c n * z ^ n := by
    funext z
    change (∫ θ, jumpIntegrand z θ ∂(B : Measure Angle)) = _
    simp_rw [jumpIntegrand_eq_tail, exponentialTail, integral_const_mul]
    congr 1
    let F (n : ℕ) (θ : Angle) : ℂ :=
      ((Nat.factorial (n + 2) : ℂ)⁻¹) * (↑(θ : ℝ) : ℂ) ^ n * z ^ n
    have hF (n : ℕ) : Continuous (F n) := by dsimp [F]; fun_prop
    have hs : Summable fun n => ∫ θ, ‖F n θ‖ ∂(B : Measure Angle) := by
      refine (hmajor ‖z‖ (norm_nonneg _)).of_nonneg_of_le
        (fun _ => integral_nonneg fun _ => norm_nonneg _) fun n => ?_
      have hle : ∀ θ : Angle,
          ‖F n θ‖ ≤ (Real.pi ^ n / (Nat.factorial (n + 2) : ℝ)) * ‖z‖ ^ n := by
        intro θ
        dsimp only [F]
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_right (hbound n θ) (by positivity)
      simpa only [integral_const, smul_eq_mul, ← mul_assoc] using
        (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          (integrable_const _) (Eventually.of_forall hle) :
          (∫ θ, ‖F n θ‖ ∂(B : Measure Angle)) ≤ ∫ _,
            (Real.pi ^ n / (Nat.factorial (n + 2) : ℝ)) * ‖z‖ ^ n ∂(B : Measure Angle))
    calc
      _ = ∫ θ, ∑' n, F n θ ∂(B : Measure Angle) := by
        congr 1 with θ
        apply tsum_congr
        intro n
        dsimp [F]
        rw [mul_pow]
        ring
      _ = ∑' n, ∫ θ, F n θ ∂(B : Measure Angle) :=
        (integral_tsum_of_summable_integral_norm
          (fun n => (hF n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hs).symm
      _ = _ := by simp only [F, integral_mul_const, c]
  change Differentiable ℂ (jumpExponent B)
  rw [he]
  exact (differentiable_id.pow 2).mul hseries

private theorem continuousCircleCharacter (b : ℤ) :
    Continuous (fun z : Circle => (z : ℂ) ^ b) := by
  simp_rw [← Circle.coe_zpow]
  exact continuous_subtype_val.comp (continuous_zpow b)

private theorem circleCharacter_exp (b : ℤ) (x : ℝ) :
    (Circle.exp x : ℂ) ^ b = Complex.exp ((b : ℂ) * (x : ℂ) * Complex.I) := by
  rw [Circle.coe_exp, ← Complex.exp_int_mul, mul_assoc]

private theorem fourierMoment_map {X : Type*} [MeasurableSpace X]
    (P : ProbabilityMeasure X) {f : X → Circle} (hf : Measurable f) (b : ℤ) :
    NoiseSpec.fourierMoment (P.map f) b = ∫ x, (f x : ℂ) ^ b ∂(P : Measure X) := by
  change (∫ x : Circle, (x : ℂ) ^ b ∂((P : Measure X).map f)) = _
  exact integral_map hf.aemeasurable (continuousCircleCharacter b).aestronglyMeasurable

private theorem jumpExponent_atom (m : ℝ≥0) (u : Angle) (z : ℂ) :
    jumpExponent (m • JumpLawSpec.angleDirac u) z = (m : ℝ) • jumpIntegrand z u := by
  change (∫ θ, jumpIntegrand z θ ∂((m : ℝ≥0∞) • Measure.dirac u)) = _
  rw [integral_smul_measure, integral_dirac, ENNReal.coe_toReal]

private theorem jumpExponent_add (B C : JumpMeasure) (z : ℂ) :
    jumpExponent (B + C) z = jumpExponent B z + jumpExponent C z := by
  change (∫ θ, jumpIntegrand z θ ∂((B : Measure Angle) + (C : Measure Angle))) = _
  exact integral_add_measure (h _) (h _)
where
  h (D : JumpMeasure) : Integrable (jumpIntegrand z) (D : Measure Angle) :=
    (continuousJumpIntegrand z).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

private theorem jumpExponent_finsetSum {ι : Type*} (s : Finset ι) (B : ι → JumpMeasure) (z : ℂ) :
    jumpExponent (∑ i ∈ s, B i) z = ∑ i ∈ s, jumpExponent (B i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [jumpExponent, NoiseDataSpec.jumpExponent]
  | insert a s ha ih => simp [Finset.sum_insert, ha, jumpExponent_add, ih]

theorem jumpLawConvolution : JumpLawSpec.jumpLawConvolution := by
  intro B C J K hJ hK b
  let P : ProbabilityMeasure (Circle × Circle) :=
    ⟨(J : Measure Circle).prod (K : Measure Circle), inferInstance⟩
  change NoiseSpec.fourierMoment (P.map (fun z => z.1 * z.2)) b =
    Complex.exp (jumpExponent (B + C) (Complex.I * (b : ℂ)))
  rw [fourierMoment_map P (by fun_prop)]
  simp only [Circle.coe_mul, mul_zpow]
  rw [show (∫ x : Circle × Circle, (x.1 : ℂ) ^ b * (x.2 : ℂ) ^ b ∂(P : Measure _)) =
      NoiseSpec.fourierMoment J b * NoiseSpec.fourierMoment K b from
    integral_prod_mul (μ := (J : Measure Circle)) (ν := (K : Measure Circle))
      (fun x : Circle => (x : ℂ) ^ b) (fun x : Circle => (x : ℂ) ^ b)]
  rw [hJ b, hK b, jumpExponent_add, Complex.exp_add]

theorem wrappedGaussianJumpLaw : JumpLawSpec.wrappedGaussianJumpLaw := by
  intro m
  dsimp only
  intro b
  let u : Angle := ⟨0, by constructor <;> linarith [Real.pi_pos]⟩
  let P : ProbabilityMeasure ℝ := ⟨gaussianReal 0 m, inferInstance⟩
  change NoiseSpec.fourierMoment (P.map Circle.exp) b =
    Complex.exp (jumpExponent (m • JumpLawSpec.angleDirac u) (Complex.I * (b : ℂ)))
  rw [fourierMoment_map P (by fun_prop)]
  simp_rw [circleCharacter_exp]
  change (∫ x, Complex.exp ((b : ℂ) * (x : ℂ) * Complex.I) ∂gaussianReal 0 m) = _
  rw [show (∫ x, Complex.exp ((b : ℂ) * (x : ℂ) * Complex.I) ∂gaussianReal 0 m) =
      charFun (gaussianReal 0 m) (b : ℝ) by
    rw [charFun_apply_real]; simp only [Complex.ofReal_intCast],
    charFun_gaussianReal, jumpExponent_atom]
  simp only [jumpIntegrand, NoiseDataSpec.jumpIntegrand, show (u : ℝ) = 0 from rfl,
    ↓reduceIte, Complex.real_smul, Complex.ofReal_intCast, Complex.ofReal_zero, mul_zero,
    mul_pow, Complex.I_sq]
  congr 1
  ring

private theorem centredPoisson_character (r : ℝ≥0) (t : ℝ) :
    (∫ k : ℕ, Complex.exp ((t : ℂ) * ((k : ℂ) - (r : ℝ)) * Complex.I)
      ∂poissonMeasure r) =
      Complex.exp ((r : ℝ) * (Complex.exp ((t : ℂ) * Complex.I) - 1 - (t : ℂ) * Complex.I)) := by
  have hchar :
      (∫ k : ℕ, Complex.exp ((t : ℂ) * (k : ℂ) * Complex.I) ∂poissonMeasure r) =
        Complex.exp ((r : ℝ) * (Complex.exp ((t : ℂ) * Complex.I) - 1)) := by
    rw [← charFun_map_cast_poissonMeasure r t, charFun_apply_real,
      integral_map (Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ)).aemeasurable
        (by fun_prop)]
    simp
  have he (k : ℕ) :
      Complex.exp ((t : ℂ) * ((k : ℂ) - (r : ℝ)) * Complex.I) =
        Complex.exp (-(t : ℂ) * (r : ℝ) * Complex.I) *
          Complex.exp ((t : ℂ) * (k : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  simp_rw [he]
  rw [integral_const_mul, hchar, ← Complex.exp_add]
  congr 1
  ring

theorem centredPoissonLaw : JumpLawSpec.centredPoissonLaw := by
  intro n u m hu
  dsimp only
  intro b
  let r (i : Fin n) : ℝ≥0 := m i / ⟨(u i : ℝ) ^ 2, sq_nonneg _⟩
  let B : JumpMeasure := ∑ i, m i • JumpLawSpec.angleDirac (u i)
  let P : ProbabilityMeasure (Fin n → ℕ) := ⟨Measure.pi (fun i => poissonMeasure (r i)), inferInstance⟩
  change NoiseSpec.fourierMoment (P.map fun c =>
      Circle.exp (∑ i, (u i : ℝ) * ((c i : ℝ) - (r i : ℝ)))) b =
    Complex.exp (jumpExponent B (Complex.I * (b : ℂ)))
  rw [fourierMoment_map P (by fun_prop)]
  simp_rw [circleCharacter_exp, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul, Complex.exp_sum]
  rw [jumpExponent_finsetSum]
  simp_rw [Complex.exp_sum, jumpExponent_atom]
  let t (i : Fin n) : ℝ := (b : ℝ) * (u i : ℝ)
  have hprod (c : Fin n → ℕ) :
      (∏ i, Complex.exp ((b : ℂ) * ↑((u i : ℝ) * ((c i : ℝ) - (r i : ℝ))) * Complex.I)) =
      ∏ i, Complex.exp ((t i : ℂ) * ((c i : ℂ) - (r i : ℝ)) * Complex.I) := by
    apply Finset.prod_congr rfl
    intro i _
    simp only [t, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_intCast,
      Complex.ofReal_natCast, mul_assoc]
  simp_rw [hprod]
  change (∫ c, (∏ i, Complex.exp ((t i : ℂ) * ((c i : ℂ) - (r i : ℝ)) * Complex.I))
    ∂Measure.pi (fun i => poissonMeasure (r i))) = _
  let f (i : Fin n) (k : ℕ) := Complex.exp ((t i : ℂ) * ((k : ℂ) - (r i : ℝ)) * Complex.I)
  change (∫ c, ∏ i, f i (c i) ∂Measure.pi (fun i => poissonMeasure (r i))) = _
  rw [integral_fintype_prod_eq_prod f]
  simp_rw [f, centredPoisson_character]
  apply Finset.prod_congr rfl
  intro i _
  congr 1
  rw [show jumpIntegrand (Complex.I * (b : ℂ)) (u i) =
      (Complex.exp (Complex.I * (b : ℂ) * (u i : ℝ)) - 1 -
        Complex.I * (b : ℂ) * (u i : ℝ)) / (↑(u i : ℝ) : ℂ) ^ 2 from
    ite_eq_right (hu i)]
  have harg : (t i : ℂ) * Complex.I = Complex.I * (b : ℂ) * (u i : ℝ) := by
    simp only [t, Complex.ofReal_mul, Complex.ofReal_intCast]
    ring
  rw [harg]
  have hr : (r i : ℝ) = (m i : ℝ) / (u i : ℝ) ^ 2 := NNReal.coe_div _ _
  rw [hr]
  simp only [Complex.ofReal_div, Complex.ofReal_pow, Complex.real_smul]
  ring

private def zeroAngle : Angle :=
  ⟨0, by constructor <;> linarith [Real.pi_pos]⟩

private theorem atom_jumpLaw_exists (m : ℝ≥0) (u : Angle) :
    ∃ J, IsJumpLaw (m • JumpLawSpec.angleDirac u) J := by
  by_cases hu : (u : ℝ) = 0
  · have h : u = zeroAngle := Subtype.ext hu
    subst u
    exact ⟨_, wrappedGaussianJumpLaw m⟩
  · simpa using
      (⟨_, centredPoissonLaw 1 (fun _ => u) (fun _ => m) (fun _ => hu)⟩ :
        ∃ J, IsJumpLaw (∑ _ : Fin 1, m • JumpLawSpec.angleDirac u) J)

private theorem finiteAtom_jumpLaw_exists (s : Finset Angle) (m : Angle → ℝ≥0) :
    ∃ J, IsJumpLaw (∑ u ∈ s, m u • JumpLawSpec.angleDirac u) J := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨J, hJ⟩ := atom_jumpLaw_exists 0 zeroAngle
    exact ⟨J, by simpa using hJ⟩
  | insert u s hu ih =>
    obtain ⟨J, hJ⟩ := atom_jumpLaw_exists (m u) u
    obtain ⟨K, hK⟩ := ih
    exact ⟨_, by simpa only [Finset.sum_insert hu] using jumpLawConvolution _ _ J K hJ hK⟩

private theorem map_simpleFunc_eq_atoms (B : JumpMeasure) (f : SimpleFunc Angle Angle) :
    B.map f = ∑ u ∈ f.range, B (f ⁻¹' {u}) • JumpLawSpec.angleDirac u := by
  classical
  apply FiniteMeasure.eq_of_forall_toMeasure_apply_eq
  intro s hs
  rw [FiniteMeasure.map_apply' _ f.aemeasurable hs, FiniteMeasure.toMeasure_sum]
  simp only [FiniteMeasure.toMeasure_smul, Measure.coe_finsetSum, Finset.sum_apply]
  change (B : Measure Angle) (f ⁻¹' s) =
    ∑ u ∈ f.range, ((B (f ⁻¹' {u}) : ℝ≥0∞) • Measure.dirac u) s
  simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply,
    FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  have he : ∀ u : Angle,
      (B : Measure Angle) (f ⁻¹' {u}) * s.indicator 1 u =
      if u ∈ s then (B : Measure Angle) (f ⁻¹' {u}) else 0 := by
    intro u
    by_cases hu : u ∈ s <;> simp [hu]
  simp_rw [he, ← Finset.sum_filter]
  rw [f.sum_measure_preimage_singleton]
  congr 1
  ext x
  simp only [mem_preimage, Finset.mem_coe, Finset.mem_filter, f.mem_range_self, true_and]

private theorem jumpMeasure_atomic_approximation (B : JumpMeasure) :
    ∃ Bs : ℕ → JumpMeasure, Tendsto Bs atTop (𝓝 B) ∧ ∀ n, ∃ J, IsJumpLaw (Bs n) J := by
  let q (n : ℕ) := SimpleFunc.approxOn (id : Angle → Angle) measurable_id univ zeroAngle
    (mem_univ _) n
  refine ⟨fun n => B.map (q n), ?_, ?_⟩
  · apply (FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mpr
    intro f
    have hmap (n : ℕ) :
        (∫ θ, f θ ∂(B.map (q n) : Measure Angle)) =
          ∫ θ, f (q n θ) ∂(B : Measure Angle) := by
      rw [FiniteMeasure.toMeasure_map, integral_map (q n).aemeasurable
        f.continuous.aestronglyMeasurable]
    simp_rw [hmap]
    refine tendsto_integral_filter_of_norm_le_const
      (.of_forall fun n => (f.continuous.measurable.comp (q n).measurable).aestronglyMeasurable)
      ⟨‖f‖, .of_forall fun n => .of_forall fun θ => f.norm_coe_le_norm _⟩
      (.of_forall fun θ => (f.continuous.tendsto θ).comp ?_)
    exact SimpleFunc.tendsto_approxOn measurable_id (mem_univ zeroAngle) (by simp)
  · intro n
    change ∃ J, IsJumpLaw (B.map (q n)) J
    rw [map_simpleFunc_eq_atoms]
    exact finiteAtom_jumpLaw_exists _ _

private theorem tendsto_fourierMoment {ι : Type*} {l : Filter ι}
    {Js : ι → ProbabilityMeasure Circle} {J : ProbabilityMeasure Circle}
    (h : Tendsto Js l (𝓝 J)) (b : ℤ) :
    Tendsto (fun i => NoiseSpec.fourierMoment (Js i) b) l (𝓝 (NoiseSpec.fourierMoment J b)) :=
  (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp h
    (BoundedContinuousFunction.mkOfCompact ⟨_, continuousCircleCharacter b⟩)

theorem jumpLawExistsUnique : JumpLawSpec.jumpLawExistsUnique := by
  intro B
  obtain ⟨Bs, hBs, hJ⟩ := jumpMeasure_atomic_approximation B
  choose Js hJs using hJ
  obtain ⟨J, φ, hφ, hlim⟩ := probabilityMeasureSubsequence (E := Circle) Js
  have hJ : IsJumpLaw B J := by
    intro b
    have h1 := tendsto_fourierMoment hlim b
    have h2 := (Complex.continuous_exp.tendsto _).comp
      ((continuousJumpExponent (Complex.I * (b : ℂ))).continuousAt.tendsto.comp
        (hBs.comp hφ.tendsto_atTop))
    exact tendsto_nhds_unique h1 (by simpa only [Function.comp_def, hJs _ b] using h2)
  refine ⟨J, hJ, fun K hK => ?_⟩
  exact (ShiftLimits.circleLaw_eq_iff_fourierMoments K J).mpr fun b => (hK b).trans (hJ b).symm

private theorem tendsto_of_fourierMoments {ι : Type*} {l : Filter ι}
    {Js : ι → ProbabilityMeasure Circle} {J : ProbabilityMeasure Circle}
    (h : ∀ b : ℤ,
      Tendsto (fun i => NoiseSpec.fourierMoment (Js i) b) l (𝓝 (NoiseSpec.fourierMoment J b))) :
    Tendsto Js l (𝓝 J) := by
  let embed : Circle → Unit → Circle := fun z _ => z
  let eval : (Unit → Circle) → Circle := fun z => z ()
  have he : Measurable embed := measurable_pi_iff.mpr fun _ => measurable_id
  have hm (P : ProbabilityMeasure Circle) (a : Unit → ℤ) :
      ShiftLimits.finiteFourierMoment (P.map embed) a = NoiseSpec.fourierMoment P (a ()) := by
    change (∫ x, ShiftLimits.finiteCircleMonomial a x ∂((P : Measure Circle).map embed)) =
      ∫ z, (z : ℂ) ^ a () ∂(P : Measure Circle)
    rw [integral_map he.aemeasurable (ShiftLimits.finiteCircleMonomial a).continuous.aestronglyMeasurable]
    exact integral_congr_ae (.of_forall fun z => Fintype.prod_unique (fun i => (z : ℂ) ^ a i))
  have hmap : Tendsto (fun i => (Js i).map embed) l (𝓝 (J.map embed)) :=
    (ShiftLimits.finiteLaw_weakConverges_iff_moments l _ _).mpr fun a => by
      simpa only [hm] using h (a ())
  have hback (P : ProbabilityMeasure Circle) : (P.map embed).map eval = P := by
    apply ProbabilityMeasure.toMeasure_injective
    change ((P : Measure Circle).map embed).map eval = _
    rw [Measure.map_map (measurable_pi_apply ()) he]
    exact Measure.map_id
  have ho : Tendsto (fun i => ((Js i).map embed).map eval) l (𝓝 ((J.map embed).map eval)) :=
    ((ProbabilityMeasure.continuous_map (f := eval) (continuous_apply ())).tendsto (J.map embed)).comp hmap
  simpa only [hback] using ho

theorem jumpLawContinuous : JumpLawSpec.jumpLawContinuous := by
  intro J hJ
  refine continuous_iff_continuousAt.mpr fun B => tendsto_of_fourierMoments fun b => ?_
  simp_rw [hJ _ b]
  exact (Complex.continuous_exp.tendsto _).comp
    (continuousJumpExponent (Complex.I * (b : ℂ))).continuousAt

end
end ComplexShiftLimits

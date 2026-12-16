import MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.Phase
import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.FiniteFourier
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Phases.PrimeFlow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Portmanteau

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace ShiftLimits.PrimeFlow

noncomputable section

abbrev curve := PrimeFlowSpec.curve
abbrev averageLaw := PrimeFlowSpec.averageLaw
abbrev torusHaar := PrimeFlowSpec.torusHaar

private theorem curve_apply (P : Finset ℕ) (t : ℝ) (p : P) :
    curve P t p = Circle.exp (t * Real.log (p.val : ℝ)) := rfl

theorem continuous_curve (P : Finset ℕ) : Continuous (curve P) := by
  apply continuous_pi
  intro p
  simp only [curve_apply]
  exact Circle.exp.continuous.comp (continuous_id.mul continuous_const)

private theorem curve_add (P : Finset ℕ) (t s : ℝ) :
    curve P (t + s) = curve P t * curve P s := by
  funext p
  simp [curve_apply, add_mul, Circle.exp_add]

/-- Independence of the prime logarithms over the integers. -/
theorem frequency_ne_zero : PrimeFlowSpec.frequencyNonzeroStatement := by
  classical
  intro P hP a ha he
  let n (b : P → ℕ) : ℕ := ∏ p : P, p.val ^ b p
  have hp (p : P) : 0 < p.val := (hP p p.property).pos
  have hn (b : P → ℕ) : n b ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ => pow_ne_zero _ (hp p).ne'
  have hlog (b : P → ℕ) :
      Real.log (n b : ℝ) = ∑ p : P, (b p : ℝ) * Real.log (p.val : ℝ) := by
    simp only [n, Nat.cast_prod, Nat.cast_pow]
    rw [Real.log_prod (fun p _ => pow_ne_zero _ (by exact_mod_cast (hp p).ne'))]
    simp only [Real.log_pow]
  have hfactor (b : P → ℕ) (p : P) : (n b).factorization p.val = b p := by
    unfold n
    rw [Nat.factorization_prod_apply (fun q _ => pow_ne_zero _ (hp q).ne')]
    simp only [Nat.Prime.factorization_pow (hP _ (Subtype.property _))]
    rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hqp
      exact Finsupp.single_eq_of_ne (fun h => hqp (Subtype.ext h.symm))
    · simp
  let b (p : P) := (a p).toNat
  let c (p : P) := (-a p).toNat
  have hc (p : P) : (a p : ℝ) = (b p : ℝ) - (c p : ℝ) := by
    exact_mod_cast (Int.toNat_sub_toNat_neg (a p)).symm
  have hlogs : Real.log (n b : ℝ) = Real.log (n c : ℝ) := by
    simp_rw [hc, sub_mul] at he
    rw [Finset.sum_sub_distrib, ← hlog, ← hlog, sub_eq_zero] at he
    exact he
  have hreal : (n b : ℝ) = (n c : ℝ) := Real.log_injOn_pos
    (by change 0 < (n b : ℝ); exact_mod_cast Nat.pos_of_ne_zero (hn b))
    (by change 0 < (n c : ℝ); exact_mod_cast Nat.pos_of_ne_zero (hn c)) hlogs
  have hnat : n b = n c := by exact_mod_cast hreal
  apply ha
  funext p
  have hbc : b p = c p := by rw [← hfactor b, ← hfactor c, hnat]
  have hz : (a p : ℝ) = 0 := by rw [hc, hbc, sub_self]
  exact_mod_cast hz

private theorem monomial_zero_moment (P : Finset ℕ) (μ : ProbabilityMeasure (P → Circle)) :
    finiteFourierMoment μ 0 = 1 := by
  change (∫ x, finiteCircleMonomial 0 x ∂(μ : Measure (P → Circle))) = 1
  simp [finiteCircleMonomial_apply, MomentsSpec.circleMonomial]

private theorem monomial_mul (P : Finset ℕ) (a : P → ℤ) (u x : P → Circle) :
    finiteCircleMonomial a (u * x) = finiteCircleMonomial a u * finiteCircleMonomial a x := by
  simp [finiteCircleMonomial_apply, MomentsSpec.circleMonomial, mul_zpow,
    Finset.prod_mul_distrib]

private theorem haar_moment_eq_zero (P : Finset ℕ) (a : P → ℤ) (ha : a ≠ 0) :
    finiteFourierMoment (torusHaar P) a = 0 := by
  classical
  let μ : Measure (P → Circle) := Measure.pi fun _ : P => (circleHaar : Measure Circle)
  have : Measure.IsMulLeftInvariant (circleHaar : Measure Circle) := by
    change Measure.IsMulLeftInvariant (Measure.haarMeasure _)
    infer_instance
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra! h
    exact ha (funext h)
  let u : P → Circle := Function.update 1 i (Circle.exp (Real.pi / (a i : ℝ)))
  have hu : finiteCircleMonomial a u = -1 := by
    rw [finiteCircleMonomial_apply]
    change (∏ j : P, (u j : ℂ) ^ a j) = -1
    rw [Finset.prod_eq_single i]
    · simp only [u, Function.update_self, ← Circle.coe_zpow, ← Circle.exp_intCast_mul]
      have hi' : (a i : ℝ) ≠ 0 := by exact_mod_cast hi
      rw [mul_div_cancel₀ _ hi', Circle.coe_exp, Complex.exp_pi_mul_I]
    · intro j _ hji
      simp [u, Function.update_of_ne hji]
    · simp
  change (∫ x, finiteCircleMonomial a x ∂μ) = 0
  have h := integral_mul_left_eq_self (μ := μ) (finiteCircleMonomial a) u
  simp only [monomial_mul, hu, neg_one_mul, integral_neg] at h
  linear_combination -h / 2

private theorem monomial_curve (P : Finset ℕ) (a : P → ℤ) (t : ℝ) :
    finiteCircleMonomial a (curve P t) =
      Complex.exp (((↑(∑ p : P, (a p : ℝ) * Real.log (p.val : ℝ)) : ℂ) * Complex.I) * t) := by
  rw [finiteCircleMonomial_apply]
  change (∏ p : P, (curve P t p : ℂ) ^ a p) = _
  simp only [curve_apply, Circle.coe_exp, ← Complex.exp_int_mul,
    ← Complex.exp_sum, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast]
  congr 1
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  ring

private theorem timeLaw_toMeasure {T : ℝ} (hT : 0 < T) :
    (PrimeFlowSpec.timeLaw T : Measure ℝ) =
      (ENNReal.ofReal T)⁻¹ • volume.restrict (Ioc 0 T) := by
  simp [PrimeFlowSpec.timeLaw, hT]

/-- For a positive cutoff, integration against the sampled law is the time average. -/
theorem integral_averageLaw (P : Finset ℕ) (f : C(P → Circle, ℂ)) {T : ℝ} (hT : 0 < T) :
    (∫ x, f x ∂(averageLaw P T : Measure (P → Circle))) =
      T⁻¹ • ∫ t in 0..T, f (curve P t) := by
  change (∫ x, f x ∂(((PrimeFlowSpec.timeLaw T).map (curve P)) :
    Measure (P → Circle))) = _
  have hm := (continuous_curve P).measurable
  rw [ProbabilityMeasure.toMeasure_map,
    integral_map hm.aemeasurable f.continuous.aestronglyMeasurable]
  rw [timeLaw_toMeasure hT, intervalIntegral.integral_of_le hT.le, integral_smul_measure,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal hT.le]

/-- The real-time window averages converge weakly to product Haar measure. -/
theorem equidistributed : PrimeFlowSpec.equidistributionStatement := by
  intro P hP
  apply (finiteLaw_weakConverges_iff_moments atTop (averageLaw P) (torusHaar P)).mpr
  intro a
  by_cases ha : a = 0
  · subst a
    simp only [monomial_zero_moment]
    exact tendsto_const_nhds
  rw [haar_moment_eq_zero P a ha]
  let b : ℝ := ∑ p : P, (a p : ℝ) * Real.log (p.val : ℝ)
  let c : ℂ := (b : ℂ) * Complex.I
  have hb : b ≠ 0 := frequency_ne_zero P hP a ha
  have hc : c ≠ 0 := mul_ne_zero (by exact_mod_cast hb) Complex.I_ne_zero
  have hexp (T : ℝ) : ‖Complex.exp (c * T)‖ = 1 := by
    have harg : c * T = (↑(b * T) : ℂ) * Complex.I := by
      simp only [c, Complex.ofReal_mul]
      ring
    rw [harg, ← Circle.coe_exp]
    exact Circle.norm_coe _
  have hlim : Tendsto (fun T : ℝ => T⁻¹ * (2 / ‖c‖)) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).mul_const (2 / ‖c‖)
  apply squeeze_zero_norm' _ hlim
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  change ‖∫ x, finiteCircleMonomial a x ∂(averageLaw P T : Measure (P → Circle))‖ ≤ _
  rw [integral_averageLaw P (finiteCircleMonomial a) hT]
  simp_rw [monomial_curve]
  change ‖T⁻¹ • (∫ t in 0..T, Complex.exp (c * t))‖ ≤ _
  rw [integral_exp_mul_complex hc, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hT), norm_div]
  gcongr
  calc
    ‖Complex.exp (c * T) - 1‖ ≤ ‖Complex.exp (c * T)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [hexp, norm_one]; norm_num

/-- The equidistribution limit in terms of continuous tests and ordinary interval integrals. -/
theorem tendsto_timeAverage (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (f : C(P → Circle, ℂ)) :
    Tendsto (fun T : ℝ => T⁻¹ • ∫ t in 0..T, f (curve P t)) atTop
      (𝓝 (∫ x, f x ∂(torusHaar P : Measure (P → Circle)))) := by
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp
    (equidistributed P hP) (BoundedContinuousFunction.mkOfCompact f)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  exact integral_averageLaw P f hT

private theorem exists_pos_mem_open (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (U : Set (P → Circle)) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ t > 0, curve P t ∈ U := by
  by_contra! h
  have : Measure.IsOpenPosMeasure (circleHaar : Measure Circle) := by
    change Measure.IsOpenPosMeasure (Measure.haarMeasure _)
    infer_instance
  have hpos : 0 < (torusHaar P : Measure (P → Circle)) U := by
    change 0 < (Measure.pi fun _ : P => (circleHaar : Measure Circle)) U
    exact hU.measure_pos _ hne
  have hl := ProbabilityMeasure.le_liminf_measure_open_of_tendsto
    (equidistributed P hP) hU
  have hz : (fun T => (averageLaw P T : Measure (P → Circle)) U) =ᶠ[atTop]
      (fun _ : ℝ => (0 : ℝ≥0∞)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    change (((PrimeFlowSpec.timeLaw T).map (curve P)) : Measure (P → Circle)) U = 0
    have hm := (continuous_curve P).measurable
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hm hU.measurableSet]
    rw [timeLaw_toMeasure hT, Measure.smul_apply, Measure.restrict_apply (hm hU.measurableSet)]
    have he : curve P ⁻¹' U ∩ Ioc 0 T = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro t ⟨ht, ht'⟩
      exact h t ht'.1 ht
    simp [he]
  rw [liminf_congr hz, liminf_const] at hl
  exact (not_lt_of_ge hl) hpos

/-- Every nonempty open subset of the finite torus is visited above any time threshold. -/
theorem exists_late_mem_open : PrimeFlowSpec.lateVisitStatement := by
  intro P hP U hU hne A
  let V := (fun x => curve P A * x) ⁻¹' U
  have hV : IsOpen V := hU.preimage (continuous_const.mul continuous_id)
  have hVne : V.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    refine ⟨(curve P A)⁻¹ * x, ?_⟩
    simpa [V, ← mul_assoc] using hx
  obtain ⟨s, hs, hmem⟩ := exists_pos_mem_open P hP V hV hVne
  refine ⟨A + s, by linarith, ?_⟩
  change curve P (A + s) ∈ U
  rw [curve_add]
  exact hmem

/-- The prime twist visits any box of nonempty open coordinate sets above any time threshold. -/
theorem exists_late_mem_box (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (U : P → Set Circle) (hU : ∀ p, IsOpen (U p)) (hne : ∀ p, (U p).Nonempty) (A : ℝ) :
    ∃ t > A, ∀ p : P, curve P t p ∈ U p := by
  choose z hz using hne
  have hopen : IsOpen (Set.univ.pi U) := isOpen_set_pi Set.finite_univ fun p _ => hU p
  have hbox : (Set.univ.pi U).Nonempty := ⟨z, fun p _ => hz p⟩
  obtain ⟨t, ht, hmem⟩ := exists_late_mem_open P hP _ hopen hbox A
  exact ⟨t, ht, fun p => hmem p (Set.mem_univ p)⟩

/-- At arbitrarily late times the weighted sum of errors at prescribed prime values is small. -/
theorem exists_weighted_approx : PrimeFlowSpec.weightedApproximationStatement := by
  intro P hP z A ε hε
  let error (x : P → Circle) : ℝ :=
    ∑ p : P, ‖(x p : ℂ) - (z p : ℂ)‖ / ((p.val : ℝ) - 1)
  have hcont : Continuous error := by
    unfold error
    apply continuous_finsetSum
    intro p _
    exact (((continuous_subtype_val.comp (continuous_apply p)).sub continuous_const).norm).div_const _
  have hopen : IsOpen (error ⁻¹' Iio ε) := isOpen_Iio.preimage hcont
  have hne : (error ⁻¹' Iio ε).Nonempty := ⟨z, by simpa [error] using hε⟩
  exact exists_late_mem_open P hP _ hopen hne A

end

end ShiftLimits.PrimeFlow

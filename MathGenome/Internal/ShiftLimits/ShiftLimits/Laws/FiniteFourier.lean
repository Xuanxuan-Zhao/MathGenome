import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.Moments
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.FiniteFourier
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

open Filter MeasureTheory
open scoped Topology Pointwise

namespace ShiftLimits

noncomputable section

abbrev finiteCircleMonomial := @FiniteFourierSpec.monomial
abbrev trigonometricPolynomials := FiniteFourierSpec.polynomials
abbrev finiteFourierMoment := @FiniteFourierSpec.moment

variable {ι : Type*} [Fintype ι]

theorem finiteCircleMonomial_apply (a : ι → ℤ) (x : ι → Circle) :
    finiteCircleMonomial a x = circleMonomial Finset.univ a x := rfl

private theorem monomial_zero :
    finiteCircleMonomial (0 : ι → ℤ) = 1 := by
  ext x
  simp [finiteCircleMonomial_apply, MomentsSpec.circleMonomial]

private theorem monomial_mul (a b : ι → ℤ) :
    finiteCircleMonomial a * finiteCircleMonomial b = finiteCircleMonomial (a + b) := by
  ext x
  simp only [ContinuousMap.mul_apply, finiteCircleMonomial_apply, MomentsSpec.circleMonomial,
    Pi.add_apply, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => (zpow_add₀ (Circle.coe_ne_zero (x i)) _ _).symm

private theorem monomial_star (a : ι → ℤ) :
    star (finiteCircleMonomial a) = finiteCircleMonomial (-a) := by
  ext x
  simp only [ContinuousMap.star_apply, finiteCircleMonomial_apply, MomentsSpec.circleMonomial,
    Pi.neg_apply]
  simp only [← starRingEnd_apply (R := ℂ), map_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Circle.coe_zpow, ← Circle.coe_inv_eq_conj, ← zpow_neg, Circle.coe_zpow]

private theorem monomial_mem (a : ι → ℤ) :
    finiteCircleMonomial a ∈ trigonometricPolynomials ι :=
  Submodule.subset_span (Set.mem_range_self a)

private def polynomialAlgebra (ι : Type*) [Fintype ι] :
    StarSubalgebra ℂ C(ι → Circle, ℂ) where
  carrier := trigonometricPolynomials ι
  zero_mem' := (trigonometricPolynomials ι).zero_mem
  add_mem' := (trigonometricPolynomials ι).add_mem
  one_mem' := by
    change (1 : C(ι → Circle, ℂ)) ∈ trigonometricPolynomials ι
    rw [← monomial_zero (ι := ι)]
    exact monomial_mem 0
  mul_mem' := by
    intro p q hp hq
    have hm := Submodule.mul_mem_mul hp hq
    change _ ∈ Submodule.span ℂ (Set.range (finiteCircleMonomial (ι := ι))) *
      Submodule.span ℂ (Set.range (finiteCircleMonomial (ι := ι))) at hm
    rw [Submodule.span_mul_span] at hm
    refine Submodule.span_le.mpr ?_ hm
    rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    change finiteCircleMonomial a * finiteCircleMonomial b ∈ trigonometricPolynomials ι
    rw [monomial_mul]
    exact monomial_mem _
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one, ← monomial_zero]
    exact (trigonometricPolynomials ι).smul_mem c (monomial_mem 0)
  star_mem' := by
    intro p hp
    change star p ∈ trigonometricPolynomials ι
    change p ∈ Submodule.span ℂ (Set.range (finiteCircleMonomial (ι := ι))) at hp
    induction hp using Submodule.span_induction with
    | mem p hp =>
        obtain ⟨a, rfl⟩ := hp
        rw [monomial_star]
        exact monomial_mem _
    | zero => simp
    | add p q _ _ hp hq =>
        simpa only [star_add] using (trigonometricPolynomials ι).add_mem hp hq
    | smul c p _ hp =>
        simpa only [star_smul] using (trigonometricPolynomials ι).smul_mem (star c) hp

private theorem monomial_coordinate [DecidableEq ι] (i : ι) (x : ι → Circle) :
    finiteCircleMonomial (fun j => if j = i then 1 else 0) x = (x i : ℂ) := by
  change (∏ j : ι, (x j : ℂ) ^ (if j = i then (1 : ℤ) else 0)) = (x i : ℂ)
  rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ i)]
  · simp
  · intro j _ hji
    simp [hji]

private theorem polynomialAlgebra_separates (ι : Type*) [Fintype ι] :
    (polynomialAlgebra ι).SeparatesPoints := by
  classical
  intro x y hxy
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
    by_contra! h
    exact hxy (funext h)
  let a : ι → ℤ := fun j => if j = i then 1 else 0
  refine ⟨finiteCircleMonomial a, ⟨finiteCircleMonomial a, monomial_mem a, rfl⟩, ?_⟩
  dsimp only [a]
  rw [monomial_coordinate, monomial_coordinate]
  exact fun h => hi (Subtype.ext h)

private theorem exists_polynomial_near (f : C(ι → Circle, ℂ)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ p ∈ trigonometricPolynomials ι, ‖p - f‖ < δ := by
  have hd : f ∈ (polynomialAlgebra ι).topologicalClosure :=
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _
      (polynomialAlgebra_separates ι)).symm ▸ trivial
  obtain ⟨p, hp, hdist⟩ := Metric.mem_closure_iff.mp hd δ hδ
  exact ⟨p, hp, by simpa [dist_comm f p, dist_eq_norm] using hdist⟩

/-- Uniform approximation by integer trigonometric polynomials with a prescribed sup bound. -/
theorem exists_trigonometricPolynomial_approx (f : C(ι → Circle, ℂ)) (R ε : ℝ)
    (hf : ‖f‖ ≤ R) (hε : 0 < ε) :
    ∃ p ∈ trigonometricPolynomials ι, ‖p‖ ≤ R ∧ ‖p - f‖ < ε := by
  let δ := ε / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hR : 0 ≤ R := (norm_nonneg f).trans hf
  obtain ⟨p, hp, hpf⟩ := exists_polynomial_near f hδ
  have hpR : ‖p‖ ≤ R + δ := by
    calc
      ‖p‖ = ‖(p - f) + f‖ := by rw [sub_add_cancel]
      _ ≤ ‖p - f‖ + ‖f‖ := norm_add_le _ _
      _ ≤ R + δ := by linarith
  let c := R / (R + δ)
  have hden : 0 < R + δ := by linarith
  have hc : 0 ≤ c := div_nonneg hR hden.le
  have hc' : c ≤ 1 := (div_le_one hden).mpr (by linarith)
  have hcR : c * (R + δ) = R := div_mul_cancel₀ R hden.ne'
  have hshrink : (1 - c) * R ≤ δ := by
    nlinarith
  have hnormc : ‖(c : ℂ)‖ = c := by simp [abs_of_nonneg hc]
  have hnormsub : ‖(1 : ℂ) - (c : ℂ)‖ = 1 - c := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hc')]
  refine ⟨(c : ℂ) • p, (trigonometricPolynomials ι).smul_mem _ hp, ?_, ?_⟩
  · rw [norm_smul, hnormc, ← hcR]
    exact mul_le_mul_of_nonneg_left hpR hc
  · have hsplit : (c : ℂ) • p - f = (c : ℂ) • (p - f) - (1 - (c : ℂ)) • f := by
      simp only [smul_sub, sub_smul, one_smul]
      abel
    rw [hsplit]
    calc
      ‖(c : ℂ) • (p - f) - (1 - (c : ℂ)) • f‖
        ≤ c * ‖p - f‖ + (1 - c) * ‖f‖ := by
          simpa only [norm_smul, hnormc, hnormsub] using
            norm_sub_le ((c : ℂ) • (p - f)) ((1 - (c : ℂ)) • f)
      _ ≤ ‖p - f‖ + δ := by
        gcongr
        · exact mul_le_of_le_one_left (norm_nonneg _) hc'
        · exact (mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr hc')).trans hshrink
      _ < ε := by dsimp [δ] at hpf ⊢; linarith

private def lawIntegral (μ : ProbabilityMeasure (ι → Circle)) : C(ι → Circle, ℂ) →ₗ[ℂ] ℂ where
  toFun f := ∫ x, f x ∂(μ : Measure (ι → Circle))
  map_add' f g :=
    integral_add ((BoundedContinuousFunction.mkOfCompact f).integrable _)
      ((BoundedContinuousFunction.mkOfCompact g).integrable _)
  map_smul' c f := integral_smul c (fun x => f x)

private theorem norm_lawIntegral_le (μ : ProbabilityMeasure (ι → Circle)) (f : C(ι → Circle, ℂ)) :
    ‖lawIntegral μ f‖ ≤ ‖f‖ := by
  change ‖∫ x, f x ∂(μ : Measure (ι → Circle))‖ ≤ ‖f‖
  simpa using norm_integral_le_of_norm_le_const
    (μ := (μ : Measure (ι → Circle)))
    (Eventually.of_forall fun x => ContinuousMap.norm_coe_le_norm f x)

private theorem tendsto_lawIntegral_polynomial {τ : Type*} {L : Filter τ}
    {μs : τ → ProbabilityMeasure (ι → Circle)} {μ : ProbabilityMeasure (ι → Circle)}
    (h : ∀ a, Tendsto (fun j => finiteFourierMoment (μs j) a) L (𝓝 (finiteFourierMoment μ a)))
    {p : C(ι → Circle, ℂ)} (hp : p ∈ trigonometricPolynomials ι) :
    Tendsto (fun j => lawIntegral (μs j) p) L (𝓝 (lawIntegral μ p)) := by
  change p ∈ Submodule.span ℂ (Set.range (finiteCircleMonomial (ι := ι))) at hp
  induction hp using Submodule.span_induction with
  | mem p hp =>
      obtain ⟨a, rfl⟩ := hp
      exact h a
  | zero => simpa only [map_zero] using tendsto_const_nhds
  | add p q _ _ hp hq => simpa only [map_add] using hp.add hq
  | smul c p _ hp => simpa only [map_smul] using tendsto_const_nhds.smul hp

/-- Weak convergence on the finite torus is equivalent to convergence of every signed moment. -/
theorem finiteLaw_weakConverges_iff_moments {ι τ : Type*} [Fintype ι] (L : Filter τ)
    (μs : τ → ProbabilityMeasure (ι → Circle)) (μ : ProbabilityMeasure (ι → Circle)) :
    WeakConverges L μs μ ↔
      ∀ a : ι → ℤ, Tendsto (fun j => finiteFourierMoment (μs j) a) L (𝓝 (finiteFourierMoment μ a)) := by
  change Tendsto μs L (𝓝 μ) ↔ _
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ]
  constructor
  · intro h a
    exact h (BoundedContinuousFunction.mkOfCompact (finiteCircleMonomial a))
  · intro h f
    let g := f.toContinuousMap
    change Tendsto (fun j => lawIntegral (μs j) g) L (𝓝 (lawIntegral μ g))
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨p, hp, hpg⟩ := exists_polynomial_near g (show 0 < ε / 3 by linarith)
    have ht := Metric.tendsto_nhds.mp (tendsto_lawIntegral_polynomial h hp) (ε / 3) (by linarith)
    have close (ν : ProbabilityMeasure (ι → Circle)) :
        dist (lawIntegral ν p) (lawIntegral ν g) < ε / 3 := by
      rw [dist_eq_norm, ← map_sub]
      exact (norm_lawIntegral_le ν (p - g)).trans_lt hpg
    filter_upwards [ht] with j hj
    calc
      dist (lawIntegral (μs j) g) (lawIntegral μ g)
        ≤ dist (lawIntegral (μs j) g) (lawIntegral (μs j) p) +
            dist (lawIntegral (μs j) p) (lawIntegral μ g) := dist_triangle _ _ _
      _ ≤ dist (lawIntegral (μs j) g) (lawIntegral (μs j) p) +
            (dist (lawIntegral (μs j) p) (lawIntegral μ p) +
             dist (lawIntegral μ p) (lawIntegral μ g)) :=
          add_le_add le_rfl (dist_triangle _ _ _)
      _ < ε := by
        rw [dist_comm (lawIntegral (μs j) g) (lawIntegral (μs j) p)]
        linarith [close (μs j), close μ]

/-- Signed Fourier moments determine the law on a finite product of circles. -/
theorem finiteLaw_eq_iff_moments (μ ν : ProbabilityMeasure (ι → Circle)) :
    μ = ν ↔ ∀ a : ι → ℤ, finiteFourierMoment μ a = finiteFourierMoment ν a := by
  constructor
  · rintro rfl a
    rfl
  · intro h
    have ht : Tendsto (fun _ : ℕ => μ) atTop (𝓝 ν) :=
      (finiteLaw_weakConverges_iff_moments atTop (fun _ : ℕ => μ) ν).mpr fun a =>
        h a ▸ tendsto_const_nhds
    exact tendsto_nhds_unique tendsto_const_nhds ht

/-- Restricting an exponent list to the sites of a marginal preserves its monomial integral. -/
theorem finiteFourierMoment_finiteMarginal (μ : ProcessLaw Circle) (H : Finset ℤ) (a : ℤ → ℤ) :
    finiteFourierMoment (finiteMarginal H μ) (fun i : H => a i) = processMoment μ H a := by
  change (∫ x, finiteCircleMonomial (fun i : H => a i) x
      ∂((μ : Measure (Path Circle)).map (finiteProjection H))) =
    ∫ x, circleMonomial H a x ∂(μ : Measure (Path Circle))
  rw [integral_map (measurable_finiteProjection H).aemeasurable
    (finiteCircleMonomial (fun i : H => a i)).continuous.aestronglyMeasurable]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => Finset.prod_coe_sort (s := H) (f := fun i => (x i : ℂ) ^ a i)

/-- Signed moments determine a one-site law in the original circle representation. -/
theorem circleLaw_eq_iff_fourierMoments (μ ν : ProbabilityMeasure Circle) :
    μ = ν ↔ ∀ a : ℤ, fourierMoment μ a = fourierMoment ν a := by
  constructor
  · rintro rfl a
    rfl
  · intro h
    let embed : Circle → Unit → Circle := fun z _ => z
    have he : Measurable embed := measurable_pi_iff.mpr fun _ => measurable_id
    have moment_map (ρ : ProbabilityMeasure Circle) (a : Unit → ℤ) :
        finiteFourierMoment (ρ.map embed) a = fourierMoment ρ (a ()) := by
      change (∫ x, finiteCircleMonomial a x ∂((ρ : Measure Circle).map embed)) =
        ∫ z, (z : ℂ) ^ a () ∂(ρ : Measure Circle)
      rw [integral_map he.aemeasurable (finiteCircleMonomial a).continuous.aestronglyMeasurable]
      apply integral_congr_ae
      exact Eventually.of_forall fun z => Fintype.prod_unique (fun i => (z : ℂ) ^ a i)
    have hmap : μ.map embed = ν.map embed :=
      (finiteLaw_eq_iff_moments _ _).mpr fun a => by rw [moment_map, moment_map, h]
    have hproj := congrArg (fun ρ : ProbabilityMeasure (Unit → Circle) =>
      (ρ : Measure (Unit → Circle)).map (fun x => x ())) hmap
    apply Subtype.ext
    change (μ : Measure Circle) = (ν : Measure Circle)
    simpa only [ProbabilityMeasure.toMeasure_map, Measure.map_map (measurable_pi_apply _) he,
      show (fun x : Unit → Circle => x ()) ∘ embed = id from rfl,
      Measure.map_id] using hproj

end

end ShiftLimits

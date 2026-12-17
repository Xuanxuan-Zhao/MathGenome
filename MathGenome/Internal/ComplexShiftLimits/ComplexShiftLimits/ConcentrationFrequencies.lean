import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ConcentrationFrequencies
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MeanInverse
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Topology.MetricSpace.Sequences

open Filter MeasureTheory Set
open scoped Topology ENNReal NNReal

namespace ComplexShiftLimits

open ConcentrationFrequenciesSpec

noncomputable section

private theorem additiveValue_mul (a : ℕ → ℝ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    additiveValue a (m * n) = additiveValue a m + additiveValue a n := by
  unfold additiveValue
  rw [Nat.factorization_mul hm hn]
  exact Finsupp.sum_add_index' (fun p ↦ by simp) (fun p j k ↦ by push_cast; ring)

private def additivePhase (a : ℕ → ℝ) (s : ℝ) : ShiftSpec.Phase :=
  ShiftLimits.Phase.ofFun (fun n ↦ Circle.exp (s * additiveValue a n))
    (by simp [additiveValue]) (by simp [additiveValue]) (by
      intro m n hm hn
      rw [additiveValue_mul a hm.ne' hn.ne', mul_add, Circle.exp_add])

private theorem additiveValue_prime (a : ℕ → ℝ) {p : ℕ} (hp : p.Prime) :
    additiveValue a p = a p := by
  simp [additiveValue, hp.factorization]

private theorem primeError_nonneg (a : ℕ → ℝ) (s t : ℝ) (p : Nat.Primes) :
    0 ≤ primeError a s t p := by
  unfold primeError
  positivity

private theorem continuous_primeError (a : ℕ → ℝ) (s : ℝ) (p : Nat.Primes) :
    Continuous (fun t ↦ primeError a s t p) := by
  change Continuous (fun t ↦ ‖(Circle.exp (s * a p) : ℂ) -
    (Circle.exp (t * Real.log ((p : ℕ) : ℝ)) : ℂ)‖ ^ 2 / ((p : ℕ) : ℝ))
  simp only [Circle.coe_exp]
  fun_prop

private theorem finite_prime_test (a : ℕ → ℝ) (s t : ℝ)
    (P : Finset Nat.Primes) (N : ℕ) (hN : ∀ p ∈ P, (p : ℕ) ≤ N) :
    ∑ p ∈ P, primeError a s t p ≤ ShiftSpec.delta N (additivePhase a s) (ShiftSpec.twist t) := by
  let emb : Nat.Primes ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
  let f (p : ℕ) := ‖(additivePhase a s p : ℂ) - (ShiftSpec.twist t p : ℂ)‖ ^ 2 / (p : ℝ)
  change _ ≤ ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, f p
  calc
    _ = ∑ p ∈ P.map emb, f p := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro p _
      change _ = ‖(Circle.exp (s * additiveValue a p) : ℂ) -
        (ShiftSpec.twist t p : ℂ)‖ ^ 2 / ((p : ℕ) : ℝ)
      rw [additiveValue_prime a p.property]
      rfl
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨q.property.one_lt.le, hN q hq⟩, q.property⟩
      · intro p _ _
        dsimp [f]
        positivity

private theorem extract_twist (a : ℕ → ℝ) (s C : ℝ)
    (h : ∀ M : ℕ, ∃ N ≥ M, ∃ t : ℝ, |t| ≤ C ∧
      ShiftSpec.delta N (additivePhase a s) (ShiftSpec.twist t) ≤ C) :
    ∃ t : ℝ, |t| ≤ C ∧ Summable (primeError a s t) ∧ ∑' p, primeError a s t p ≤ C := by
  choose N hN t ht hd using h
  obtain ⟨v, hv, φ, hφ, hlim⟩ :=
    (isCompact_Icc (a := -C) (b := C)).tendsto_subseq (fun j ↦ abs_le.mp (ht j))
  refine ⟨v, abs_le.mpr hv, ?_⟩
  have hsum (P : Finset Nat.Primes) : ∑ p ∈ P, primeError a s v p ≤ C := by
    have hc : Continuous (fun t ↦ ∑ p ∈ P, primeError a s t p) :=
      continuous_finsetSum _ (fun p _ ↦ continuous_primeError a s p)
    apply le_of_tendsto (hc.continuousAt.tendsto.comp hlim)
    filter_upwards [(eventually_ge_atTop (P.sup (fun p : Nat.Primes ↦ (p : ℕ))))]
      with j hj
    exact (finite_prime_test a s (t (φ j)) P (N (φ j)) fun p hp ↦
      (Finset.le_sup (f := fun p : Nat.Primes ↦ (p : ℕ)) hp).trans
        (hj.trans ((hφ.id_le j).trans (hN (φ j))))).trans (hd (φ j))
  exact ⟨summable_of_sum_le (primeError_nonneg a s v) hsum,
    Real.tsum_le_of_sum_le (primeError_nonneg a s v) hsum⟩

private def gaussianWeight (b : ℝ) (s : ℝ) : ℝ≥0 :=
  ⟨Real.exp (-b * s ^ 2), (Real.exp_pos _).le⟩

private def gaussianMeasure (b : ℝ) : Measure ℝ :=
  volume.withDensity (fun s ↦ (gaussianWeight b s : ℝ≥0∞))

private theorem gaussianWeight_measurable (b : ℝ) : Measurable (gaussianWeight b) := by
  have h : Continuous (fun s : ℝ ↦ Real.exp (-b * s ^ 2)) := by fun_prop
  exact (h.subtype_mk _).measurable

private theorem gaussianMeasure_finite {b : ℝ} (hb : 0 < b) :
    IsFiniteMeasure (gaussianMeasure b) := by
  apply isFiniteMeasure_withDensity
  have hf := (integrable_exp_neg_mul_sq hb).2
  rw [hasFiniteIntegral_iff_enorm] at hf
  convert hf.ne using 2
  funext s
  rw [Real.enorm_eq_ofReal (Real.exp_pos _).le]
  exact ENNReal.ofReal_coe_nnreal.symm

private theorem gaussianMeasure_mass (b : ℝ) :
    (gaussianMeasure b).real univ = √(Real.pi / b) := by
  calc
    _ = ∫ _ : ℝ, (1 : ℝ) ∂gaussianMeasure b := by simp
    _ = _ := by
      rw [gaussianMeasure, integral_withDensity_eq_integral_smul (gaussianWeight_measurable b)]
      change (∫ x : ℝ, Real.exp (-b * x ^ 2) * 1) = _
      simpa only [mul_one] using integral_gaussian b

private theorem gaussian_transform {b : ℝ} (hb : 0 < b) (x : ℝ) :
    (∫ s : ℝ, (Circle.exp (s * x) : ℂ) ∂gaussianMeasure b) =
      ((√(Real.pi / b) * Real.exp (-x ^ 2 / (4 * b)) : ℝ) : ℂ) := by
  rw [gaussianMeasure, integral_withDensity_eq_integral_smul (gaussianWeight_measurable b)]
  have he (s : ℝ) :
      gaussianWeight b s • (Circle.exp (s * x) : ℂ) =
      Complex.exp (Complex.I * (x : ℂ) * (s : ℂ)) *
        Complex.exp (-(b : ℂ) * (s : ℂ) ^ 2) := by
    rw [NNReal.smul_def, Complex.real_smul, Circle.coe_exp]
    change (Real.exp (-b * s ^ 2) : ℂ) * _ = _
    push_cast
    ring_nf
  simp_rw [he]
  rw [fourierIntegral_gaussian (b := (b : ℂ)) (by simpa using hb)]
  have hs : ((√(Real.pi / b) : ℝ) : ℂ) =
      ((Real.pi : ℂ) / (b : ℂ)) ^ (1 / 2 : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    push_cast
    norm_num
  rw [← hs]
  push_cast
  rfl

private def phaseMean (a : ℕ → ℝ) (N : ℕ) (s : ℝ) : ℂ :=
  (∑ n ∈ Finset.Icc 1 N, (Circle.exp (s * additiveValue a n) : ℂ)) / (N : ℂ)

private theorem continuous_phaseMean (a : ℕ → ℝ) (N : ℕ) :
    Continuous (phaseMean a N) := by
  unfold phaseMean
  simp only [Circle.coe_exp]
  fun_prop

private theorem norm_phaseMean_le_one (a : ℕ → ℝ) {N : ℕ} (hN : 0 < N) (s : ℝ) :
    ‖phaseMean a N s‖ ≤ 1 := by
  rw [phaseMean, norm_div, Complex.norm_natCast, div_le_iff₀ (by exact_mod_cast hN), one_mul]
  refine (norm_sum_le _ _).trans ?_
  simp only [Circle.norm_coe, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc, Nat.add_sub_cancel, le_refl]

private theorem prefix_concentration_count (a : ℕ → ℝ) (R δ : ℝ)
    (N : ShiftSpec.Positive)
    (h : ENNReal.ofReal δ ≤
      (ShiftSpec.uniformPrefix N : Measure ℕ) {n | |additiveValue a n| ≤ R}) :
    δ * (N : ℕ) ≤ (((Finset.Icc 1 (N : ℕ)).filter
      (fun n ↦ |additiveValue a n| ≤ R)).card : ℝ) := by
  classical
  let S := Finset.Icc 1 (N : ℕ)
  let T := S.filter (fun n ↦ |additiveValue a n| ≤ R)
  have hST : S ∩ T = T := Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
  have hval : (ShiftSpec.uniformPrefix N : Measure ℕ) {n | |additiveValue a n| ≤ R} =
      (T.card : ℝ≥0∞) / (N : ℕ) := by
    change ProbabilityTheory.uniformOn (Set.Icc 1 (N : ℕ)) _ = _
    rw [← Finset.coe_Icc]
    have hset : (S : Set ℕ) ∩ {n | |additiveValue a n| ≤ R} = (S : Set ℕ) ∩ (T : Set ℕ) := by
      ext n
      simp [T]
    rw [ProbabilityTheory.uniformOn, ProbabilityTheory.cond_apply S.measurableSet, hset,
      ← Finset.coe_inter, hST, Measure.count_apply_finset, Measure.count_apply_finset,
      ← ENNReal.div_eq_inv_mul]
    simp [S]
  rw [hval, ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast N.ne_zero)) (by simp)] at h
  have h' := ENNReal.toReal_mono (by simp) h
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h'
  exact (mul_le_mul_of_nonneg_right (le_max_left δ 0) (by positivity)).trans h'

private theorem gaussian_mean_lower (a : ℕ → ℝ) (R δ : ℝ) (hR : 0 < R)
    (N : ShiftSpec.Positive)
    (h : ENNReal.ofReal δ ≤
      (ShiftSpec.uniformPrefix N : Measure ℕ) {n | |additiveValue a n| ≤ R}) :
    (δ / 2) * √(Real.pi / R ^ 2) ≤
      ∫ s, ‖phaseMean a (N : ℕ) s‖ ∂gaussianMeasure (R ^ 2) := by
  classical
  let b := R ^ 2
  let μ := gaussianMeasure b
  have hb : 0 < b := by dsimp [b]; positivity
  let : IsFiniteMeasure μ := gaussianMeasure_finite hb
  let J := √(Real.pi / b)
  let S := Finset.Icc 1 (N : ℕ)
  let T := S.filter (fun n ↦ |additiveValue a n| ≤ R)
  let K (n : ℕ) := Real.exp (-(additiveValue a n) ^ 2 / (4 * b))
  have hK (n : ℕ) (hn : n ∈ T) : 1 / 2 ≤ K n := by
    have ha := abs_le.mp (Finset.mem_filter.mp hn).2
    have hs : (additiveValue a n) ^ 2 ≤ b := by
      dsimp [b]
      have hh := mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr ha.1)
      nlinarith
    have harg : -(additiveValue a n) ^ 2 / (4 * b) ≥ -(1 / 4 : ℝ) := by
      apply (le_div_iff₀ (by positivity)).2
      linarith
    dsimp [K]
    linarith [Real.add_one_le_exp (-(additiveValue a n) ^ 2 / (4 * b))]
  have hsum : δ * (N : ℕ) / 2 ≤ ∑ n ∈ S, K n := by
    calc
      _ ≤ (T.card : ℝ) / 2 := by linarith [prefix_concentration_count a R δ N h]
      _ = ∑ _n ∈ T, (1 / 2 : ℝ) := by simp [div_eq_mul_inv]
      _ ≤ ∑ n ∈ T, K n := Finset.sum_le_sum hK
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun n _ _ ↦ (Real.exp_pos _).le)
  have hintegrable (n : ℕ) :
      Integrable (fun s : ℝ ↦ (Circle.exp (s * additiveValue a n) : ℂ)) μ := by
    apply (integrable_const (1 : ℝ)).mono'
    · simp only [Circle.coe_exp]
      exact (show Continuous (fun s : ℝ ↦ Complex.exp ((↑(s * additiveValue a n) : ℂ) *
        Complex.I)) by fun_prop).aestronglyMeasurable
    · exact ae_of_all _ (fun s ↦ (Circle.norm_coe (Circle.exp (s * additiveValue a n))).le)
  have hcalc :
      (∫ s, phaseMean a (N : ℕ) s ∂μ) =
        ((J * (∑ n ∈ S, K n) / (N : ℕ) : ℝ) : ℂ) := by
    unfold phaseMean
    rw [integral_div, integral_finsetSum _ (fun n _ ↦ hintegrable n)]
    rw [Finset.mul_sum]
    push_cast
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    simpa only [Circle.coe_exp, Complex.ofReal_mul] using gaussian_transform hb (additiveValue a n)
  calc
    _ ≤ ‖∫ s, phaseMean a (N : ℕ) s ∂μ‖ := by
      rw [hcalc, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
      · apply (le_div_iff₀ (by exact_mod_cast N.pos)).2
        calc
          _ = J * (δ * (N : ℕ) / 2) := by change _ * J * _ = _; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg _)
      · exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _)
          (Finset.sum_nonneg (fun _ _ ↦ (Real.exp_pos _).le))) (by positivity)
    _ ≤ _ := norm_integral_le_integral_norm _

private theorem gaussian_large_mean_set (a : ℕ → ℝ) (R δ : ℝ) (hR : 0 < R)
    (hδ : 0 < δ) (N : ShiftSpec.Positive)
    (h : ENNReal.ofReal δ ≤
      (ShiftSpec.uniformPrefix N : Measure ℕ) {n | |additiveValue a n| ≤ R}) :
    ENNReal.ofReal (δ / 4 * √(Real.pi / R ^ 2)) ≤
      gaussianMeasure (R ^ 2) {s | δ / 4 ≤ ‖phaseMean a (N : ℕ) s‖} := by
  let μ := gaussianMeasure (R ^ 2)
  let : IsFiniteMeasure μ := gaussianMeasure_finite (by positivity)
  let g (s : ℝ) := ‖phaseMean a (N : ℕ) s‖
  let T : Set ℝ := {s | δ / 4 ≤ g s}
  have hg : Continuous g := (continuous_phaseMean a _).norm
  have hT : MeasurableSet T := measurableSet_le measurable_const hg.measurable
  have hi : Integrable g μ := (integrable_const (1 : ℝ)).mono' hg.aestronglyMeasurable
    (ae_of_all _ fun s ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact norm_phaseMean_le_one a N.pos s)
  have hI : Integrable (T.indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hT
  have hub s : g s ≤ δ / 4 + T.indicator (fun _ ↦ (1 : ℝ)) s := by
    by_cases hs : s ∈ T
    · rw [indicator_of_mem hs]
      linarith [norm_phaseMean_le_one a N.pos s]
    · rw [indicator_of_notMem hs, add_zero]
      exact le_of_lt (lt_of_not_ge hs)
  have hmono := integral_mono hi ((integrable_const (δ / 4)).add hI) hub
  change (∫ x, g x ∂μ) ≤ ∫ x, δ / 4 + T.indicator (fun _ ↦ (1 : ℝ)) x ∂μ at hmono
  rw [integral_add (integrable_const _) hI, integral_indicator hT, integral_const,
    integral_const, smul_eq_mul, smul_eq_mul, mul_one, measureReal_restrict_apply_univ,
    gaussianMeasure_mass] at hmono
  have hl := gaussian_mean_lower a R δ hR N h
  apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ T)).2
  change _ ≤ μ.real T
  linarith

/-- Additive concentration at arbitrarily large cutoffs supplies a positive-measure
set of additive phases with a uniformly bounded twist and prime distance. -/
theorem concentrationFrequencies : concentrationFrequenciesStatement := by
  intro δ hδ
  obtain ⟨C, hC⟩ := meanInverse (δ / 4) (by positivity)
  refine ⟨C, ?_⟩
  intro a R hR h
  choose N hN hconc using h
  let μ := gaussianMeasure (R ^ 2)
  let : IsFiniteMeasure μ := gaussianMeasure_finite (by positivity)
  let A (j : ℕ) : Set ℝ := {s | δ / 4 ≤ ‖phaseMean a (N j : ℕ) s‖}
  let B (M : ℕ) : Set ℝ := ⋃ j ≥ M, A j
  -- Every tail union has the same positive lower bound for its Gaussian measure.
  let F : Set ℝ := ⋂ M, B M
  have hA (j : ℕ) : MeasurableSet (A j) :=
    measurableSet_le measurable_const (continuous_phaseMean a _).norm.measurable
  have hB (M : ℕ) : MeasurableSet (B M) := MeasurableSet.iUnion fun j ↦
    MeasurableSet.iUnion fun _ ↦ hA j
  have hF : MeasurableSet F := MeasurableSet.iInter hB
  have hAnti : Antitone B := by
    intro i j hij s hs
    obtain ⟨k, hk⟩ := mem_iUnion.mp hs
    obtain ⟨hjk, hk⟩ := mem_iUnion.mp hk
    exact mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hij.trans hjk, hk⟩⟩
  have hmass : ENNReal.ofReal (δ / 4 * √(Real.pi / R ^ 2)) ≤ μ F := by
    change _ ≤ μ (⋂ M, B M)
    rw [hAnti.measure_iInter (fun M ↦ (hB M).nullMeasurableSet)
      ⟨0, measure_ne_top _ _⟩]
    exact le_iInf fun M ↦
      (gaussian_large_mean_set a R δ hR hδ (N M) (hconc M)).trans
        (measure_mono (show A M ⊆ B M from subset_iUnion₂ (s := fun j _ ↦ A j) M le_rfl))
  have hpos : 0 < μ F := lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity)) hmass
  have hvpos : 0 < volume F := by
    by_contra! hz
    exact hpos.ne' (withDensity_absolutelyContinuous _ _ (nonpos_iff_eq_zero.mp hz))
  have hex : ∃ k : ℕ, 0 < volume (F ∩ Metric.ball (0 : ℝ) k) := by
    by_contra! hk
    have hc : F = ⋃ k : ℕ, F ∩ Metric.ball (0 : ℝ) k := by
      rw [← inter_iUnion, Metric.iUnion_ball_nat, inter_univ]
    have hz : volume F = 0 := by
      rw [hc]
      exact measure_iUnion_null fun k ↦ nonpos_iff_eq_zero.mp (hk k)
    exact hvpos.ne' hz
  obtain ⟨k, hk⟩ := hex
  refine ⟨F ∩ Metric.ball (0 : ℝ) k, Metric.isBounded_ball.subset inter_subset_right,
    hF.inter Metric.isOpen_ball.measurableSet, hk, ?_⟩
  intro s hs
  apply extract_twist a s C
  intro M
  obtain ⟨j, hj⟩ := mem_iUnion.mp (mem_iInter.mp hs.1 M)
  obtain ⟨hMj, hj⟩ := mem_iUnion.mp hj
  have hl : δ / 4 * (N j : ℕ) ≤
      ‖∑ n ∈ Finset.Icc 1 (N j : ℕ), (additivePhase a s n : ℂ)‖ := by
    change δ / 4 ≤ ‖phaseMean a (N j : ℕ) s‖ at hj
    rw [phaseMean, norm_div, Complex.norm_natCast,
      le_div_iff₀ (by exact_mod_cast (N j).pos)] at hj
    exact hj
  exact ⟨(N j : ℕ), hMj.trans (hN j), hC (N j : ℕ) (N j).pos _ hl⟩

end

end ComplexShiftLimits

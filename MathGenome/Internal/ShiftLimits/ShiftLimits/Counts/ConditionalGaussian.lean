import MathGenome.Internal.ShiftLimits.ShiftLimits.Counts.GaussianMarginal
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Counts.ConditionalGaussian
import Batteries.Tactic.OpenPrivate

open Filter Finset MeasureTheory Matrix ProbabilityTheory
open scoped BigOperators Topology RealInnerProductSpace

namespace ShiftLimits

open ConditionalGaussianSpec MarkTruncationSpec
open private mem_primesUpTo_nat discardedPrimes_eq_sdiff norm_mark_le_max
  maxPrimeMarkNorm_nonneg cutoffPower_tendsto from MathGenome.Internal.ShiftLimits.ShiftLimits.Counts.MarkTruncation
open private integrable_uniformPrefix from MathGenome.Internal.ShiftLimits.ShiftLimits.Counts.GaussianMarginal
open private prefix_divisibility from MathGenome.Internal.ShiftLimits.ShiftLimits.Counts.DivisorMoments

noncomputable section

private theorem countPrimes_subset {N : ℕ → ℕ+} {r : ℕ} (counts : CountData N r) (j : ℕ) :
    countBinsUnion (counts.bins j) ⊆ primesUpTo (N j) := by
  intro p hp
  obtain ⟨a, _, ha⟩ := mem_biUnion.mp hp
  obtain ⟨hprime, _, hle⟩ := counts.prime_mem j a p ha
  exact mem_primesUpTo_nat.mpr ⟨hprime, hle⟩

private theorem integral_dvd_indicator_le (N : ℕ+) {p : ℕ} (hp : 0 < p) :
    (∫ n : ℕ, (if p ∣ n then (1 : ℝ) else 0) ∂(ProcessSpec.uniformPrefix N : Measure ℕ)) ≤ 1 / (p : ℝ) := by
  rw [← prefixAverage_eq_integral_uniformPrefix, prefix_divisibility]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  simpa only [one_mul, ← Nat.cast_mul] using
    (Nat.cast_le.mpr (Nat.div_mul_le_self (N : ℕ) p) :
      ((((N : ℕ) / p) * p : ℕ) : ℝ) ≤ (N : ℝ))

private theorem deletion_bounds {d : ℕ} (N : ℕ+) (B : Finset ℕ)
    (hB : B ⊆ primesUpTo N) (b : ℕ → MarkVector d) (C : ℝ)
    (hC : reciprocalPrimeMass B ≤ C) :
    (∫ n, ‖centeredMarkSum N b n - centeredMarkSum N (deleteCountMarks B b) n‖
      ∂(ProcessSpec.uniformPrefix N : Measure ℕ)) ≤ 2 * C * maxPrimeMarkNorm N b ∧
    ∀ i k, |primeMarkSecondMoment N b i k -
      primeMarkSecondMoment N (deleteCountMarks B b) i k| ≤ maxPrimeMarkNorm N b ^ 2 * C := by
  let m := maxPrimeMarkNorm N b
  have hm : 0 ≤ m := maxPrimeMarkNorm_nonneg _ _
  have hNorm (p) (hp : p ∈ B) : ‖b p‖ ≤ m := norm_mark_le_max _ (hB hp)
  have hSplit {E : Type} [AddCommGroup E] (f : ℕ → E) :
      (∑ p ∈ primesUpTo N, if p ∈ B then f p else 0) = ∑ p ∈ B, f p := by
    rw [← sum_filter]
    congr 1
    ext p
    exact mem_filter.trans ⟨And.right, fun hp => ⟨hB hp, hp⟩⟩
  constructor
  · let μ := (ProcessSpec.uniformPrefix N : Measure ℕ)
    let g := fun (p n : ℕ) => ((if p ∣ n then (1 : ℝ) else 0) + 1 / (p : ℝ)) * m
    have hb (n : ℕ) :
        ‖centeredMarkSum N b n - centeredMarkSum N (deleteCountMarks B b) n‖ ≤
          ∑ p ∈ B, g p n := by
      let f := fun p : ℕ => ((if p ∣ n then (1 : ℝ) else 0) - 1 / (p : ℝ)) • b p
      have hsub : centeredMarkSum N b n - centeredMarkSum N (deleteCountMarks B b) n =
          ∑ p ∈ B, f p := by
        unfold centeredMarkSum MarksSpec.centeredMarkSum
        rw [← sum_sub_distrib, ← hSplit f]
        apply sum_congr rfl
        intro p _
        by_cases hp : p ∈ B <;> simp [hp, deleteCountMarks, f]
      rw [hsub]
      refine (norm_sum_le _ _).trans (sum_le_sum fun p hp => ?_)
      rw [norm_smul, Real.norm_eq_abs]
      have ha : 0 ≤ (if p ∣ n then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      refine mul_le_mul ?_ (hNorm p hp) (norm_nonneg _) (by positivity)
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg ha, abs_of_nonneg (by positivity : 0 ≤ (1 : ℝ) / p)])
    calc
      _ ≤ ∫ n, ∑ p ∈ B, g p n ∂μ :=
        integral_mono (integrable_uniformPrefix N _) (integrable_uniformPrefix N _) hb
      _ = ∑ p ∈ B, ∫ n, g p n ∂μ :=
        integral_finsetSum _ (fun p _ => integrable_uniformPrefix N _)
      _ ≤ ∑ p ∈ B, (1 / (p : ℝ)) * (2 * m) := by
        apply sum_le_sum
        intro p hp
        have hpp := (mem_primesUpTo_nat.mp (hB hp)).1.pos
        change (∫ n, ((if p ∣ n then (1 : ℝ) else 0) + 1 / (p : ℝ)) * m ∂μ) ≤ _
        rw [integral_mul_const, integral_add (integrable_uniformPrefix N _) (integrable_const _),
          integral_const, probReal_univ, one_smul]
        have h := mul_le_mul_of_nonneg_right (add_le_add_right (integral_dvd_indicator_le N hpp) (1 / (p : ℝ))) hm
        convert h using 1 <;> ring
      _ ≤ _ := by
        rw [← sum_mul]
        calc
          _ ≤ C * (2 * m) := mul_le_mul_of_nonneg_right hC (by positivity)
          _ = _ := by ring
  · intro i k
    let f := fun p : ℕ => b p i * b p k / (p : ℝ)
    change |(∑ p ∈ primesUpTo N, f p) -
      ∑ p ∈ primesUpTo N, (deleteCountMarks B b p) i * (deleteCountMarks B b p) k / (p : ℝ)| ≤ _
    rw [← sum_sub_distrib]
    have hterm (p : ℕ) : f p -
        (deleteCountMarks B b p) i * (deleteCountMarks B b p) k / (p : ℝ) =
          if p ∈ B then f p else 0 := by
      by_cases hp : p ∈ B <;> simp [hp, deleteCountMarks, f]
    simp_rw [hterm]
    rw [hSplit f]
    calc
      _ ≤ ∑ p ∈ B, |f p| := by simpa only [Real.norm_eq_abs] using norm_sum_le B f
      _ ≤ ∑ p ∈ B, m ^ 2 * (1 / (p : ℝ)) := by
        apply sum_le_sum
        intro p hp
        have hcoord (a : Fin d) : |b p a| ≤ m :=
          (PiLp.norm_apply_le (b p) a).trans (hNorm p hp)
        dsimp [f]
        rw [abs_div, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (p : ℝ) from Nat.cast_nonneg p), ← div_eq_mul_one_div, pow_two]
        exact div_le_div_of_nonneg_right
          (mul_le_mul (hcoord i) (hcoord k) (abs_nonneg _) hm) (Nat.cast_nonneg p)
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left hC (sq_nonneg m)

theorem MarkData.delete_count_marks : deletionStatement := by
  intro N r d counts data
  let B := fun j => countBinsUnion (counts.bins j)
  let b := fun j => deleteCountMarks (B j) (data.marks j)
  let m := fun j => maxPrimeMarkNorm (N j) (data.marks j)
  obtain ⟨C, hC⟩ := counts.mass_bounded
  have hbounds j := deletion_bounds (N j) (B j) (countPrimes_subset counts j)
    (data.marks j) C (hC j)
  have hm : Tendsto m atTop (𝓝 0) := data.max_norm_tendsto
  have hMax (j : ℕ) : maxPrimeMarkNorm (N j) (b j) ≤ m j := by
    apply NNReal.coe_le_coe.mpr
    apply Finset.sup_le
    intro p hp
    by_cases h : p ∈ B j
    · simp [b, deleteCountMarks, h]
    · simpa [b, deleteCountMarks, h] using
        (le_sup (f := fun q => ‖data.marks j q‖₊) hp)
  refine ⟨⟨⟨b, data.covariance, data.cutoff_tendsto, ?_, ?_⟩, rfl, rfl⟩, ?_⟩
  · exact squeeze_zero (fun j => maxPrimeMarkNorm_nonneg _ _) hMax hm
  · intro i k
    have hDiff : Tendsto (fun j => primeMarkSecondMoment (N j) (data.marks j) i k -
        primeMarkSecondMoment (N j) (b j) i k) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      have hSq : Tendsto (fun j => m j ^ 2 * C) atTop (𝓝 0) := by
        simpa using (hm.pow 2).mul_const C
      exact squeeze_zero (fun j => norm_nonneg _) (fun j => by
        simpa only [Real.norm_eq_abs] using (hbounds j).2 i k) hSq
    convert (data.second_moment_tendsto i k).sub hDiff using 1
    · ext j
      ring
    · simp
  · have hLin : Tendsto (fun j => (2 * C) * m j) atTop (𝓝 0) := by
      simpa using hm.const_mul (2 * C)
    exact squeeze_zero (fun j => integral_nonneg fun _ => norm_nonneg _)
      (fun j => (hbounds j).1) hLin

/-- Conditioning the positive uniform sample on divisibility gives the uniform
measure on the multiples within the sample interval. -/
theorem conditionalPrefix_eq_cond (N : ℕ+) (P : ℕ) :
    conditionalPrefix N P =
      ProbabilityTheory.cond (ProcessSpec.uniformPrefix N : Measure ℕ) {n | P ∣ n} := by
  change ProbabilityTheory.cond Measure.count (Set.Icc 1 (N : ℕ) ∩ {n | P ∣ n}) =
    ProbabilityTheory.cond (ProbabilityTheory.cond Measure.count (Set.Icc 1 (N : ℕ)))
      {n | P ∣ n}
  exact (cond_cond_eq_cond_inter' MeasurableSet.of_discrete MeasurableSet.of_discrete
    (Measure.count_apply_lt_top.2 (Set.finite_Icc 1 (N : ℕ))).ne).symm

private theorem conditionalPrefix_eq_map (N M : ℕ+) (P : ℕ) (hP : 0 < P)
    (hM : (M : ℕ) = (N : ℕ) / P) :
    conditionalPrefix N P =
      Measure.map (fun u => P * u) (ProcessSpec.uniformPrefix M : Measure ℕ) := by
  let A := Set.Icc 1 (M : ℕ)
  let B := Set.Icc 1 (N : ℕ) ∩ {n | P ∣ n}
  let f := fun u : ℕ => P * u
  have hf : Function.Injective f := fun _ _ h => Nat.eq_of_mul_eq_mul_left hP h
  have hmeas : Measurable f := Measurable.of_discrete
  have himage : f '' A = B := by
    ext n
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hu' : 1 ≤ u ∧ u ≤ (M : ℕ) := hu
      refine ⟨⟨Nat.succ_le_of_lt (Nat.mul_pos hP hu'.1), ?_⟩, dvd_mul_right _ _⟩
      exact (Nat.mul_le_mul_left P hu'.2).trans (by rw [hM, mul_comm]; exact Nat.div_mul_le_self _ _)
    · rintro ⟨⟨hn₁, hn₂⟩, u, rfl⟩
      refine ⟨u, ⟨?_, ?_⟩, rfl⟩
      · cases u with
        | zero => simp at hn₁
        | succ u => omega
      · rw [hM, Nat.le_div_iff_mul_le hP, mul_comm]
        exact hn₂
  change uniformOn B = Measure.map f (uniformOn A)
  ext T hT : 1
  rw [Measure.map_apply hmeas hT, uniformOn, uniformOn,
    cond_apply MeasurableSet.of_discrete, cond_apply MeasurableSet.of_discrete, ← himage,
    Measure.count_injective_image hf, ← Set.image_inter_preimage,
    Measure.count_injective_image hf]

private theorem markSum_at_multiple {d : ℕ} (N M P : ℕ) (S B : Finset ℕ)
    (hS : S ⊆ B) (hprime : ∀ p ∈ S, p.Prime) (hP : P = ∏ p ∈ S, p)
    (hM : M ≤ N) (b : ℕ → MarkVector d) {u : ℕ} (hu : 1 ≤ u) (huM : u ≤ M) :
    centeredMarkSum N (deleteCountMarks B b) (P * u) =
      centeredMarkSum M (deleteCountMarks B b) u -
        ∑ p ∈ discardedPrimes N (M : ℝ), ((1 : ℝ) / p) • deleteCountMarks B b p := by
  have hdvd (p : ℕ) (hp : p.Prime) (hpB : p ∉ B) : p ∣ P * u ↔ p ∣ u := by
    rw [hp.dvd_mul, or_iff_right]
    intro h
    rw [hP] at h
    obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff id).mp h
    exact hpB (hS ((Nat.prime_dvd_prime_iff_eq hp (hprime q hq)).mp hpq ▸ hq))
  have hsame : centeredMarkSum N (deleteCountMarks B b) (P * u) =
      centeredMarkSum N (deleteCountMarks B b) u := by
    unfold centeredMarkSum MarksSpec.centeredMarkSum
    apply sum_congr rfl
    intro p hp
    by_cases h : p ∈ B
    · simp [deleteCountMarks, h]
    · simp only [hdvd p (mem_primesUpTo_nat.mp hp).1 h]
  rw [hsame, discardedPrimes_eq_sdiff (by positivity : (0 : ℝ) ≤ M), Nat.floor_natCast]
  have hsub : primesUpTo M ⊆ primesUpTo N := fun p hp =>
    have ⟨h₁, h₂⟩ := mem_primesUpTo_nat.mp hp
    mem_primesUpTo_nat.mpr ⟨h₁, h₂.trans hM⟩
  unfold centeredMarkSum MarksSpec.centeredMarkSum
  rw [← sum_sdiff hsub]
  have ht : (∑ p ∈ primesUpTo N \ primesUpTo M,
      ((if p ∣ u then (1 : ℝ) else 0) - 1 / (p : ℝ)) • deleteCountMarks B b p) =
        -(∑ p ∈ primesUpTo N \ primesUpTo M, (1 / (p : ℝ)) • deleteCountMarks B b p) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro p hp
    have hpN := mem_primesUpTo_nat.mp (mem_sdiff.mp hp).1
    have hpM : M < p := lt_of_not_ge fun h =>
      (mem_sdiff.mp hp).2 (mem_primesUpTo_nat.mpr ⟨hpN.1, h⟩)
    have hnd : ¬ p ∣ u := fun h => (not_le_of_gt hpM) ((Nat.le_of_dvd hu h).trans huM)
    simp [hnd, neg_smul]
  rw [ht]
  abel

private theorem quotient_lower_bound {N M : ℕ+} {P : ℕ} (hP : 0 < P)
    (hM : (M : ℕ) = (N : ℕ) / P) {η : ℝ}
    (hPow : (P : ℝ) ≤ (N : ℝ) ^ (1 - η)) (hLarge : 2 ≤ (N : ℝ) ^ (η / 2)) :
    (N : ℝ) ^ (η / 2) ≤ (M : ℝ) := by
  have hN : 0 < (N : ℝ) := by positivity
  have hPr : 0 < (P : ℝ) := by positivity
  have h₁ : (N : ℝ) ^ η ≤ (N : ℝ) / (P : ℝ) := by
    rw [Real.rpow_sub hN, Real.rpow_one] at hPow
    exact (le_div_iff₀ hPr).2 (by
      simpa only [mul_comm] using (le_div_iff₀ (Real.rpow_pos_of_pos hN η)).1 hPow)
  have h₂ : (N : ℝ) / (P : ℝ) < (M : ℝ) + 1 := by
    apply (div_lt_iff₀ hPr).2
    rw [← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_mul, Nat.cast_lt]
    exact (Nat.div_lt_iff_lt_mul hP).1 (by rw [← hM]; omega)
  rw [show η = (η / 2) * 2 by ring, Real.rpow_mul hN.le, Real.rpow_two] at h₁
  nlinarith

private theorem moving_conditional_characteristic {N : ℕ → ℕ+} {r d : ℕ}
    (counts : CountData N r) (data : MarkData N d) (v : MarkVector d)
    (η : ℝ) (hη : 0 < η) (hη' : η < 1 / 2)
    (S : ℕ → Finset ℕ) (hS : ∀ j, S j ⊆ countBinsUnion (counts.bins j))
    (hPow : ∀ j, ((∏ p ∈ S j, p : ℕ) : ℝ) ≤ (N j : ℝ) ^ (1 - η)) :
    Tendsto (fun j => ∫ n, Complex.exp ((↑⟪v, centeredMarkSum (N j)
      (deleteCountMarks (countBinsUnion (counts.bins j)) (data.marks j)) n⟫ : ℂ) *
        Complex.I) ∂conditionalPrefix (N j) (∏ p ∈ S j, p))
      atTop (𝓝 (Complex.exp (-(↑(v ⬝ᵥ data.covariance *ᵥ v) : ℂ) / 2))) := by
  let B := fun j => countBinsUnion (counts.bins j)
  let P := fun j => ∏ p ∈ S j, p
  have hprime (j p) (hp : p ∈ S j) : p.Prime :=
    (mem_primesUpTo_nat.mp (countPrimes_subset counts j (hS j hp))).1
  have hP j : 0 < P j := prod_pos fun p hp => (hprime j p hp).pos
  have hPN (j : ℕ) : P j ≤ (N j : ℕ) := by
    apply (Nat.cast_le (α := ℝ)).mp
    refine (hPow j).trans ?_
    have h := Real.rpow_le_rpow_of_exponent_le
      (show (1 : ℝ) ≤ (N j : ℝ) from by exact_mod_cast (N j).pos)
      (show 1 - η ≤ 1 by linarith)
    simpa only [Real.rpow_one] using h
  let M : ℕ → ℕ+ := fun j => ⟨(N j : ℕ) / P j, Nat.div_pos (hPN j) (hP j)⟩
  have hM (j : ℕ) : (M j : ℕ) ≤ (N j : ℕ) := Nat.div_le_self _ _
  have hCut : ∀ᶠ j in atTop, (N j : ℝ) ^ (η / 2) ≤ (M j : ℝ) ∧ M j ≤ N j := by
    filter_upwards [(cutoffPower_tendsto data.cutoff_tendsto
      (show 0 < η / 2 by positivity)).eventually_ge_atTop 2] with j hj
    exact ⟨quotient_lower_bound (hP j) rfl (hPow j) hj, hM j⟩
  obtain ⟨⟨deleted, hdeleted, hcov⟩, _⟩ := MarkData.delete_count_marks counts data
  obtain ⟨⟨tail, htail, htailCov⟩, hcenter⟩ :=
    MarkData.moving_cutoff deleted (η / 2) (by positivity) (by linarith) M hCut
  let center := fun j => ∑ p ∈ discardedPrimes (N j) (M j : ℝ),
    ((1 : ℝ) / p) • deleted.marks j p
  have hphase : Tendsto (fun j => Complex.exp ((- (↑⟪v, center j⟫ : ℂ)) * Complex.I))
      atTop (𝓝 1) := by
    have hc : Continuous (fun x : MarkVector d => Complex.exp (-(↑⟪v, x⟫ : ℂ) * Complex.I)) := by
      fun_prop
    simpa [center, Function.comp_def] using (hc.continuousAt (x := (0 : MarkVector d))).tendsto.comp hcenter
  have hchar := markMarginal_characteristic tail v 1
  simp only [one_mul, one_pow, htailCov, hcov] at hchar
  apply (by simpa only [one_mul] using hphase.mul hchar : Tendsto _ _ _).congr'
  apply Eventually.of_forall
  intro j
  dsimp only
  change _ = ∫ n, _ ∂conditionalPrefix (N j) (P j)
  rw [conditionalPrefix_eq_map (N j) (M j) (P j) (hP j) rfl]
  rw [integral_map Measurable.of_discrete.aemeasurable
    (Measurable.of_discrete.aestronglyMeasurable)]
  rw [← integral_const_mul]
  apply integral_congr_ae
  have hSupport : ∀ᵐ u ∂(ProcessSpec.uniformPrefix (M j) : Measure ℕ),
      1 ≤ u ∧ u ≤ (M j : ℕ) := by
    change ∀ᵐ u ∂uniformOn (Set.Icc 1 (M j : ℕ)), u ∈ Set.Icc 1 (M j : ℕ)
    rw [uniformOn, ProbabilityTheory.cond]
    exact Measure.ae_smul_measure (ae_restrict_mem MeasurableSet.of_discrete) _
  filter_upwards [hSupport] with u hu
  have hs := markSum_at_multiple (N j : ℕ) (M j : ℕ) (P j) (S j) (B j)
    (hS j) (hprime j) rfl (hM j) (data.marks j) hu.1 hu.2
  have hc : center j = ∑ p ∈ discardedPrimes (N j) (M j : ℝ),
      ((1 : ℝ) / p) • deleteCountMarks (B j) (data.marks j) p := by
    simp [center, hdeleted, B]
  rw [hs, ← hc, inner_sub_right, Complex.ofReal_sub, sub_mul, sub_eq_add_neg,
    Complex.exp_add, htail, hdeleted]
  rw [neg_mul]
  exact mul_comm _ _

theorem markMarginal_conditional_characteristic : convergenceStatement := by
  classical
  intro N r d counts data v η hη hη' ε hε
  let B := fun j => countBinsUnion (counts.bins j)
  let limit := Complex.exp (-(↑(v ⬝ᵥ data.covariance *ᵥ v) : ℂ) / 2)
  let good := fun j (S : Finset ℕ) =>
    ‖(∫ n, Complex.exp ((↑⟪v, centeredMarkSum (N j)
      (deleteCountMarks (B j) (data.marks j)) n⟫ : ℂ) * Complex.I)
        ∂conditionalPrefix (N j) (∏ p ∈ S, p)) - limit‖ < ε
  let admissible := fun j (S : Finset ℕ) =>
    S ⊆ B j ∧ ((∏ p ∈ S, p : ℕ) : ℝ) ≤ (N j : ℝ) ^ (1 - η)
  let bad := fun j => ∃ S, admissible j S ∧ ¬ good j S
  let select := fun j => if h : bad j then h.choose else ∅
  have hselect (j : ℕ) : admissible j (select j) := by
    by_cases h : bad j
    · simpa only [select, dite_eq_left h] using h.choose_spec.1
    · simp only [select, dite_eq_right h, admissible, empty_subset, prod_empty, Nat.cast_one, true_and]
      exact Real.one_le_rpow (by exact_mod_cast (N j).pos) (by linarith)
  have ht := moving_conditional_characteristic counts data v η hη hη' select
    (fun j => (hselect j).1) (fun j => (hselect j).2)
  have hgood : ∀ᶠ j in atTop, good j (select j) := by
    simpa only [good, dist_eq_norm, B, limit] using (Metric.tendsto_nhds.mp ht) ε hε
  filter_upwards [hgood] with j hj S hS
  dsimp only
  intro hP
  change good j S
  by_contra h
  have hb : bad j := ⟨S, ⟨hS, hP⟩, h⟩
  exact hb.choose_spec.2 (by simpa only [select, dite_eq_left hb] using hj)

end

end ShiftLimits

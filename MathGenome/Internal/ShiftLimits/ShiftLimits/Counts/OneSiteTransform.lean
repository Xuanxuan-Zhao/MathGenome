import MathGenome.Internal.ShiftLimits.ShiftLimits.Counts.ConditionalGaussian
import MathGenome.Internal.ShiftLimits.ShiftLimits.Counts.CountTightness
import MathGenome.Internal.ShiftLimits.ShiftLimits.Counts.LargeProduct
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Counts.OneSiteTransform
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Finset.Sort

open Filter MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Topology ENNReal RealInnerProductSpace

namespace ShiftLimits

open OneSiteTransformSpec
open private integrable_uniformPrefix from MathGenome.Internal.ShiftLimits.ShiftLimits.Counts.GaussianMarginal
open private prefix_divisibility from MathGenome.Internal.ShiftLimits.ShiftLimits.Counts.DivisorMoments
open private descFactorial_eq_sum_embeddings prod_dvd_iff_forall
  cast_div_div_le_inv primeCount_eq_card totalCount_eq_count_union
  from MathGenome.Internal.ShiftLimits.ShiftLimits.Counts.CountTightness

noncomputable section

private abbrev μ (N : ℕ+) : Measure ℕ := ProcessSpec.uniformPrefix N

private lemma norm_phase (x : ℝ) : ‖phase x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I x

private lemma phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  simp only [phase, Complex.ofReal_add, add_mul, Complex.exp_add]

private lemma phase_sub_le (x y : ℝ) : ‖phase x - phase y‖ ≤ ‖x - y‖ := by
  rw [show phase x - phase y = (phase (x-y) - 1) * phase y by
    rw [sub_mul, ← phase_add, sub_add_cancel, one_mul], norm_mul, norm_phase, mul_one]
  simpa only [phase, mul_comm Complex.I] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := x - y))

private def divisorError (N : ℕ+) (P : ℕ) (f : ℕ → ℂ) (c : ℂ) : ℂ :=
  ∫ n, (if P ∣ n then f n - c else 0) ∂μ N

private lemma real_divisibility_mass (N : ℕ+) (P : ℕ) :
    (μ N).real {n | P ∣ n} = (((N : ℕ) / P : ℕ) : ℝ) / (N : ℕ) := by
  rw [← prefix_divisibility N P, prefixAverage_eq_integral_uniformPrefix]
  simpa only [Set.indicator, Set.mem_ofPred_eq, smul_eq_mul, mul_one] using
    (integral_indicator_const (μ := μ N) (s := {n | P ∣ n})
      (1 : ℝ) MeasurableSet.of_discrete).symm

private lemma divisorError_cond (N : ℕ+) (P : ℕ) (f : ℕ → ℂ) (c : ℂ)
    (hP : P ≤ (N : ℕ)) (hpos : 0 < P) :
    divisorError N P f c = (μ N).real {n | P ∣ n} •
      ((∫ n, f n ∂ConditionalGaussianSpec.conditionalPrefix N P) - c) := by
  let A : Set ℕ := {n | P ∣ n}
  have hA : MeasurableSet A := MeasurableSet.of_discrete
  have hA₀ : μ N A ≠ 0 := by
    have hw := real_divisibility_mass N P
    change (μ N).real A = _ at hw
    intro hz
    rw [Measure.real, hz, ENNReal.toReal_zero] at hw
    have : 0 < (((N : ℕ) / P : ℕ) : ℝ) / (N : ℕ) :=
      div_pos (by exact_mod_cast Nat.div_pos hP hpos) (by positivity)
    linarith
  have hAtop : μ N A ≠ ∞ := measure_ne_top _ _
  have hcond : IsProbabilityMeasure (cond (μ N) A) :=
    cond_isProbabilityMeasure_of_finite hA₀ hAtop
  have hre : μ N A • cond (μ N) A = (μ N).restrict A := by
    rw [ProbabilityTheory.cond, smul_smul, ENNReal.mul_inv_cancel hA₀ hAtop, one_smul]
  unfold divisorError
  have hfun : (fun n => if P ∣ n then f n - c else 0) = A.indicator (fun n => f n - c) := by
    funext n
    by_cases h : P ∣ n <;> simp [A, Set.indicator, h]
  rw [hfun]
  rw [integral_indicator hA, ← hre, integral_smul_measure, conditionalPrefix_eq_cond]
  change _ = (μ N).real A • ((∫ n, f n ∂cond (μ N) A) - c)
  congr 1
  have hif : Integrable f (ProbabilityTheory.cond (μ N) A) :=
    (integrable_uniformPrefix N f).restrict.smul_measure (ENNReal.inv_ne_top.mpr hA₀)
  rw [integral_sub hif (integrable_const _), integral_const]
  simp [Measure.real]

private lemma divisorError_le (N : ℕ+) (P : ℕ) (f : ℕ → ℂ) (c : ℂ)
    (hf : ∀ n, ‖f n‖ = 1) :
    ‖divisorError N P f c‖ ≤ (1 + ‖c‖) * ((((N : ℕ) / P : ℕ) : ℝ) / (N : ℕ)) := by
  rw [divisorError, ← real_divisibility_mass]
  calc
    _ ≤ ∫ n, (if P ∣ n then 1 + ‖c‖ else 0) ∂μ N := by
      apply norm_integral_le_of_norm_le (integrable_uniformPrefix N _)
      filter_upwards with n
      split_ifs with h
      · exact (norm_sub_le _ _).trans_eq (by rw [hf])
      · simp
    _ = _ := by
      simpa [Set.indicator, smul_eq_mul, mul_comm] using
        (integral_indicator_const (μ := μ N) (s := {n | P ∣ n})
          (1 + ‖c‖) MeasurableSet.of_discrete)

private lemma countBinPrime {N : ℕ → ℕ+} {r : ℕ} (counts : CountData N r)
    {j p : ℕ} (hp : p ∈ countBinsUnion (counts.bins j)) : Nat.Prime p := by
  obtain ⟨a, _, ha⟩ := mem_biUnion.mp hp
  exact (counts.prime_mem j a p ha).1

private lemma ordered_divisor_errors {N : ℕ → ℕ+} {r d : ℕ}
    (counts : CountData N r) (data : MarkData N d) (v : MarkVector d) (k : ℕ) :
    Tendsto (fun j =>
      ∑ p : Fin k → ↥(countBinsUnion (counts.bins j)),
        if Function.Injective p then
          ‖divisorError (N j) (∏ i, (p i : ℕ))
            (deletedMarkPhase (N j) (counts.bins j) (data.marks j) v)
            (gaussianFactor v data.covariance)‖ else 0) atTop (𝓝 0) := by
  classical
  let B := fun j => countBinsUnion (counts.bins j)
  let f := fun j => deletedMarkPhase (N j) (counts.bins j) (data.marks j) v
  let c := gaussianFactor v data.covariance
  obtain ⟨C, hC⟩ := counts.mass_bounded
  have hmass0 j : 0 ≤ reciprocalPrimeMass (B j) := sum_nonneg fun _ _ => by positivity
  have hC0 : 0 ≤ C := (hmass0 0).trans (hC 0)
  have hbound : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ j in atTop,
      ∀ η : ℝ, 0 < η → η < 1 / 2 →
        largeProductMass (B j) (N j) k η ≤ K * (η + 1 / Real.log (N j : ℕ)) := by
    by_cases hk : 0 < k
    · exact largeProductBound_of_countData counts hk
    · have hk0 : k = 0 := by omega
      refine ⟨0, le_rfl, Eventually.of_forall fun j η hη hη' => ?_⟩
      have hpow : 1 ≤ (N j : ℝ) ^ (1 - η) :=
        Real.one_le_rpow (by exact_mod_cast (N j).pos) (by linarith)
      subst k
      unfold largeProductMass LargeProductSpec.largeProductMass
      simp only [Finset.univ_eq_empty, prod_empty, Nat.cast_one, not_lt.mpr hpow,
        false_and, and_false, ite_false, sum_const_zero, zero_mul, le_refl]
  obtain ⟨K, hK, hb⟩ := hbound
  have hlog : Tendsto (fun j => 1 / Real.log (N j : ℕ)) atTop (𝓝 0) := by
    have hcut : Tendsto (fun j => ((N j : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp counts.cutoff_tendsto
    simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp hcut)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η : ℝ := min (1 / 4) (ε / (4 * (1 + ‖c‖) * (K + 1)))
  let δ : ℝ := ε / (4 * (C ^ k + 1))
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη' : η < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hgauss := markMarginal_conditional_characteristic counts data v η hη hη' δ hδ
  filter_upwards [hb, hgauss, (tendsto_order.mp hlog).2 η hη] with j hj hg hjlog
  have hpoint (p : Fin k → ↥(B j)) :
      (if Function.Injective p then
        ‖divisorError (N j) (∏ i, (p i : ℕ)) (f j) c‖ else 0) ≤
      δ * (∏ i, (1 : ℝ) / (p i : ℕ)) +
      (1 + ‖c‖) * (if Function.Injective p ∧
        (N j : ℝ) ^ (1 - η) < ((∏ i, (p i : ℕ) : ℕ) : ℝ) ∧
        (∏ i, (p i : ℕ)) ≤ (N j : ℕ) then
        (1 : ℝ) / ((∏ i, (p i : ℕ) : ℕ) : ℝ) else 0) := by
    let P : ℕ := ∏ i, (p i : ℕ)
    have hpos : 0 < P := prod_pos fun i _ => (countBinPrime counts (p i).property).pos
    have hinv : (∏ i, (1 : ℝ) / (p i : ℕ)) = 1 / (P : ℝ) := by
      simp [P, Nat.cast_prod]
    rw [hinv]
    change (if Function.Injective p then ‖divisorError (N j) P (f j) c‖ else 0) ≤
      δ * (1 / (P : ℝ)) + (1 + ‖c‖) * (if Function.Injective p ∧
        (N j : ℝ) ^ (1 - η) < (P : ℝ) ∧ P ≤ (N j : ℕ) then 1 / (P : ℝ) else 0)
    by_cases hi : Function.Injective p
    · rw [ite_eq_left hi]
      by_cases hPN : P ≤ (N j : ℕ)
      · by_cases hsmall : (P : ℝ) ≤ (N j : ℝ) ^ (1 - η)
        · rw [ite_eq_right (fun h => not_lt_of_ge hsmall h.2.1), mul_zero, add_zero]
          let S := univ.image (fun i => (p i : ℕ))
          have hS : S ⊆ B j := by
            intro x hx
            obtain ⟨i, _, rfl⟩ := mem_image.mp hx
            exact (p i).property
          have hprod : ∏ x ∈ S, x = P :=
            prod_image (Subtype.val_injective.comp hi).injOn
          have hgood := hg S hS
          dsimp only at hgood
          rw [hprod] at hgood
          have hgood' : ‖(∫ n, f j n ∂ConditionalGaussianSpec.conditionalPrefix (N j) P) - c‖ < δ :=
            hgood hsmall
          rw [divisorError_cond _ _ _ _ hPN hpos, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (measureReal_nonneg (μ := μ (N j))), real_divisibility_mass]
          calc
            _ ≤ (1 / (P : ℝ)) * δ :=
              mul_le_mul (cast_div_div_le_inv (N j) hpos) hgood'.le (norm_nonneg _) (by positivity)
            _ = _ := mul_comm _ _
        · rw [ite_eq_left ⟨hi, lt_of_not_ge hsmall, hPN⟩]
          exact ((divisorError_le _ _ _ _ (fun n => norm_phase _)).trans
            (mul_le_mul_of_nonneg_left (cast_div_div_le_inv (N j) hpos) (by positivity))).trans
              (le_add_of_nonneg_left (by positivity))
      · have hz := divisorError_le (N j) P (f j) c (fun n => norm_phase _)
        rw [divisibilityWeightZero _ _ (lt_of_not_ge hPN), mul_zero] at hz
        rw [ite_eq_right (fun h => hPN h.2.2), mul_zero, add_zero]
        exact hz.trans (by positivity)
    · rw [ite_eq_right hi, ite_eq_right (fun h => hi h.1), mul_zero, add_zero]
      positivity
  have hsum : (∑ p : Fin k → ↥(B j), ∏ i, (1 : ℝ) / (p i : ℕ)) =
      reciprocalPrimeMass (B j) ^ k := by
    calc
      _ = (∑ p : ↥(B j), (1 : ℝ) / (p : ℕ)) ^ k :=
        (Fintype.sum_pow (fun p : ↥(B j) => (1 : ℝ) / (p : ℕ)) k).symm
      _ = _ := by
        congr 1
        exact (B j).sum_attach (fun p : ℕ => (1 : ℝ) / p)
  have he (x : Fin k → ↥(B j)) : 0 ≤
      (if Function.Injective x then ‖divisorError (N j) (∏ i, (x i : ℕ)) (f j) c‖ else 0) := by
    split_ifs <;> positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sum_nonneg fun x _ => he x)]
  have hm : (∑ p : Fin k → ↥(B j), if Function.Injective p ∧
      (N j : ℝ) ^ (1 - η) < ((∏ i, (p i : ℕ) : ℕ) : ℝ) ∧
      (∏ i, (p i : ℕ)) ≤ (N j : ℕ) then (1 : ℝ) / ((∏ i, (p i : ℕ) : ℕ) : ℝ) else 0) =
      largeProductMass (B j) (N j) k η := by
    unfold largeProductMass LargeProductSpec.largeProductMass
    apply sum_congr rfl
    intro p _
    dsimp only
  calc
    _ ≤ δ * reciprocalPrimeMass (B j) ^ k + (1 + ‖c‖) * largeProductMass (B j) (N j) k η := by
      simpa only [sum_add_distrib, ← mul_sum, hsum, hm] using sum_le_sum (s := univ) (fun p _ => hpoint p)
    _ ≤ δ * C ^ k + (1 + ‖c‖) * (K * (η + η)) := by
      gcongr
      · exact hmass0 j
      · exact hC j
      · exact (hj η hη hη').trans (by gcongr)
    _ < ε := by
      have h₁ : δ * (C ^ k + 1) = ε / 4 := by
        dsimp [δ]
        field_simp
      have h₂ : η * (4 * (1 + ‖c‖) * (K + 1)) ≤ ε := by
        apply (le_div_iff₀ (by positivity : 0 < 4 * (1 + ‖c‖) * (K + 1))).mp
        exact min_le_right _ _
      nlinarith [mul_nonneg hη.le (show 0 ≤ 1 + ‖c‖ by positivity)]


private lemma weighted_divisor_errors {N : ℕ → ℕ+} {r d : ℕ}
    (counts : CountData N r) (data : MarkData N d) (v : MarkVector d) (k : ℕ)
    {ι : ℕ → Type} (t : ∀ j, Finset (ι j))
    (e : ∀ j, ι j → Fin k → ↥(countBinsUnion (counts.bins j)))
    (he : ∀ j, Set.InjOn (e j) (t j))
    (hi : ∀ j x, x ∈ t j → Function.Injective (e j x))
    (w : ∀ j, ι j → ℂ) (L : ℝ) (hL : 0 ≤ L)
    (hw : ∀ j x, x ∈ t j → ‖w j x‖ ≤ L) :
    Tendsto (fun j => ∑ x ∈ t j, w j x * divisorError (N j) (∏ a, (e j x a : ℕ))
        (deletedMarkPhase (N j) (counts.bins j) (data.marks j) v)
        (gaussianFactor v data.covariance)) atTop (𝓝 0) := by
  classical
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have ht := (ordered_divisor_errors counts data v k).const_mul L
  simp only [mul_zero] at ht
  refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) ht
  let f := fun p : Fin k → ↥(countBinsUnion (counts.bins j)) =>
    if Function.Injective p then
      ‖divisorError (N j) (∏ i, (p i : ℕ))
        (deletedMarkPhase (N j) (counts.bins j) (data.marks j) v)
        (gaussianFactor v data.covariance)‖ else 0
  calc
    _ ≤ ∑ x ∈ t j, L * f (e j x) := by
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro x hx
      dsimp only [f]
      rw [ite_eq_left (hi j x hx), norm_mul]
      gcongr
      exact hw j x hx
    _ = L * ∑ p ∈ (t j).image (e j), f p := by
      rw [mul_sum, sum_image (he j)]
    _ ≤ L * ∑ p, f p := by
      refine mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun p _ _ => ?_) hL
      dsimp [f]
      split_ifs <;> positivity

private lemma integrated_difference (N : ℕ+) (W f : ℕ → ℂ) (c : ℂ) :
    (∫ n, W n * f n ∂μ N) - c * (∫ n, W n ∂μ N) =
      ∫ n, W n * (f n - c) ∂μ N := by
  rw [← integral_const_mul c, ← integral_sub (integrable_uniformPrefix N _)
    (integrable_uniformPrefix N _)]
  congr 1
  funext n
  ring

private lemma integral_selection_sum {ι : Type*} (N : ℕ+) (t : Finset ι)
    (w : ι → ℂ) (P : ι → ℕ) (f : ℕ → ℂ) (c : ℂ) :
    (∫ n, (∑ x ∈ t, if P x ∣ n then w x else 0) * (f n - c) ∂μ N) =
      ∑ x ∈ t, w x * divisorError N (P x) f c := by
  simp_rw [sum_mul]
  rw [integral_finsetSum _ (fun _ _ => integrable_uniformPrefix N _)]
  apply sum_congr rfl
  intro x hx
  rw [divisorError, ← integral_const_mul]
  congr 1
  funext n
  split_ifs <;> simp

theorem oneSite_mixedFactorial : mixedFactorialStatement := by
  classical
  intro N r d counts data l v
  let k := ∑ a, l a
  let code : Fin k ≃ (Σ a, Fin (l a)) :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, k])).symm
  let B := counts.bins
  let ι := fun j => ∀ a, Fin (l a) ↪ ↥(B j a)
  let e (j : ℕ) (q : ι j) (i : Fin k) : ↥(countBinsUnion (B j)) :=
    ⟨q (code i).1 (code i).2, mem_biUnion.mpr
      ⟨(code i).1, mem_univ _, (q (code i).1 (code i).2).property⟩⟩
  have he (j : ℕ) : Function.Injective (e j) := by
    intro x y h
    funext a
    apply DFunLike.ext
    intro i
    apply Subtype.ext
    have hval := congrArg (fun g : Fin k → ↥(countBinsUnion (B j)) =>
      (g (code.symm ⟨a,i⟩) : ℕ)) h
    change (x (code (code.symm ⟨a,i⟩)).1 (code (code.symm ⟨a,i⟩)).2 : ℕ) =
      (y (code (code.symm ⟨a,i⟩)).1 (code (code.symm ⟨a,i⟩)).2 : ℕ) at hval
    rw [code.apply_symm_apply] at hval
    exact hval
  have hi (j : ℕ) (q : ι j) : Function.Injective (e j q) := by
    intro i i' h
    apply code.injective
    have hv := congrArg Subtype.val h
    change (q (code i).1 (code i).2 : ℕ) = (q (code i').1 (code i').2 : ℕ) at hv
    revert hv
    generalize code i = x
    generalize code i' = y
    rcases x with ⟨a, u⟩
    rcases y with ⟨b, u'⟩
    intro h
    change (q a u : ℕ) = (q b u' : ℕ) at h
    have hab : a = b := by
      by_contra hne
      exact disjoint_left.mp (counts.disjoint_bins j hne) (q a u).property (h ▸ (q b u').property)
    subst b
    cases (q a).injective (Subtype.ext h)
    rfl
  have hpoint (j n : ℕ) :
      mixedFactorial (B j) l n = ∑ q : ι j, if (∏ i, (e j q i : ℕ)) ∣ n then 1 else 0 := by
    unfold mixedFactorial
    have hfactor (a : Fin r) :
        ((primeCount (B j a) n).descFactorial (l a) : ℂ) =
          ∑ q : Fin (l a) ↪ ↥(B j a), if ∀ i, (q i : ℕ) ∣ n then 1 else 0 := by
      have h := congrArg Complex.ofReal (descFactorial_eq_sum_embeddings (B j a) n (l a))
      push_cast at h
      simpa only [apply_ite, Complex.ofReal_one, Complex.ofReal_zero] using h
    simp_rw [hfactor, Fintype.prod_sum]
    apply sum_congr rfl
    intro q _
    have hd : (∏ i, (e j q i : ℕ)) ∣ n ↔ ∀ i, (e j q i : ℕ) ∣ n := by
      simpa using (prod_dvd_iff_forall (s := univ) (p := fun i => (e j q i : ℕ)) (n := n)
        (fun i _ => countBinPrime counts (e j q i).property)
        ((Subtype.val_injective.comp (hi j q)).injOn))
    rw [if_congr hd rfl rfl]
    by_cases h : ∀ a i, (q a i : ℕ) ∣ n
    · simp [h, e]
    · have h' : ¬ ∀ i, (e j q i : ℕ) ∣ n := by
        intro h'
        apply h
        intro a i
        have hv := h' (code.symm ⟨a,i⟩)
        change (q (code (code.symm ⟨a,i⟩)).1 (code (code.symm ⟨a,i⟩)).2 : ℕ) ∣ n at hv
        rw [code.apply_symm_apply] at hv
        exact hv
      rw [ite_eq_right h']
      obtain ⟨a, ha⟩ := not_forall.mp h
      exact prod_eq_zero (mem_univ a) (ite_eq_right ha)
  have h := weighted_divisor_errors counts data v k (fun j => @univ (ι j) _)
    e (fun j => (he j).injOn) (fun j q _ => hi j q) (fun _ _ => 1) 1
    zero_le_one (by simp)
  refine h.congr' (Eventually.of_forall fun j => ?_)
  dsimp only
  rw [integrated_difference]
  have hpoint' (n : ℕ) : mixedFactorial (counts.bins j) l n =
      ∑ q : ι j, if (∏ i, (e j q i : ℕ)) ∣ n then 1 else 0 := hpoint j n
  simp_rw [hpoint']
  rw [integral_selection_sum]

private lemma prefixMean_eq_integral (N : ℕ+) (f : ℕ → ℝ) :
    CountTightnessSpec.prefixMean N f = ∫ n, f n ∂μ N := by
  rw [← prefixAverage_eq_integral_uniformPrefix]
  unfold CountTightnessSpec.prefixMean DivisorMomentsSpec.prefixAverage
  congr 1
  symm
  apply sum_bij (fun i _ => i + 1)
  · intro i hi
    simp only [mem_range] at hi
    simp only [mem_Icc]
    omega
  · intro a ha b hb hab
    omega
  · intro b hb
    simp only [mem_Icc] at hb
    exact ⟨b-1, mem_range.mpr (by omega), by omega⟩
  · intros
    rfl

theorem oneSite_degreeAbsoluteBound : degreeAbsoluteBoundStatement := by
  classical
  intro N r counts C hC j k s hs
  let B := countBinsUnion (counts.bins j)
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := by positivity
  have hm := totalCountFactorialBound (N j) (counts.bins j) C (counts.disjoint_bins j)
    (fun a p hp => (counts.prime_mem j a p hp).1) (hC j) k
  rw [prefixMean_eq_integral] at hm
  simp only [totalCount_eq_count_union (counts.disjoint_bins j), primeCount_eq_card] at hm
  apply (integral_mono (integrable_uniformPrefix (N j) _) (integrable_uniformPrefix (N j) _)
    (g := fun n => (2 ^ k / (k.factorial : ℝ)) *
      (((B.filter (· ∣ n)).card).descFactorial k : ℝ)) ?_).trans
  · rw [integral_const_mul, mul_pow, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by positivity)) hfac.le
  · intro n
    calc
      _ ≤ ∑ S ∈ (B.filter (· ∣ n)).powersetCard k, (2 : ℝ)^k := by
        apply sum_le_sum
        intro S hS
        rw [← (mem_powersetCard.mp hS).2, ← prod_const]
        exact Finset.prod_le_prod₀ (fun p _ => norm_nonneg (s p)) (fun p _ => hs p)
      _ = _ := by
        dsimp only
        rw [sum_const, nsmul_eq_mul, card_powersetCard,
          Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
        field_simp

private def primeAngle {r : ℕ} (B : Fin r → Finset ℕ) (θ : Fin r → ℝ) (p : ℕ) : ℝ :=
  ∑ a, if p ∈ B a then θ a else 0

private lemma phase_countAngle {r : ℕ} (B : Fin r → Finset ℕ) (θ : Fin r → ℝ)
    (hdis : Pairwise (fun a b => Disjoint (B a) (B b))) (n : ℕ) :
    phase (countAngle B θ n) =
      ∏ p ∈ (countBinsUnion B).filter (· ∣ n), phase (primeAngle B θ p) := by
  classical
  have hp (a : Fin r) (p : ℕ) (h : p ∈ B a) : primeAngle B θ p = θ a := by
    unfold primeAngle
    rw [sum_eq_single a]
    · simp [h]
    · intro b _ hba
      exact ite_eq_right (fun hb => disjoint_left.mp (hdis hba) hb h)
    · simp
  have hsum : ∑ p ∈ (countBinsUnion B).filter (· ∣ n), primeAngle B θ p = countAngle B θ n := by
    rw [sum_filter]
    unfold countAngle countBinsUnion MarksSpec.countBinsUnion
    rw [sum_biUnion (fun a _ b _ hab => hdis hab)]
    apply sum_congr rfl
    intro a _
    rw [← sum_filter]
    have hc : MarksSpec.countVector B n a = (B a |>.filter (· ∣ n)).card := primeCount_eq_card _ _
    rw [hc]
    calc
      _ = ∑ p ∈ (B a).filter (· ∣ n), θ a :=
        sum_congr rfl fun p h => hp a p (mem_filter.mp h).1
      _ = _ := by simp [mul_comm]
  rw [← hsum]
  unfold phase
  push_cast
  simp only [sum_mul, Complex.exp_sum]

private def degreeTerm (B : Finset ℕ) (k : ℕ) (s : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ S ∈ (B.filter (· ∣ n)).powersetCard k, ∏ p ∈ S, s p

private lemma degreeTerm_eq_selection (B : Finset ℕ) (k : ℕ) (s : ℕ → ℂ)
    (hp : ∀ p ∈ B, Nat.Prime p) (n : ℕ) :
    degreeTerm B k s n =
      ∑ S ∈ B.powersetCard k, if (∏ p ∈ S, p) ∣ n then ∏ p ∈ S, s p else 0 := by
  classical
  have hset : (B.filter (· ∣ n)).powersetCard k =
      (B.powersetCard k).filter (fun S => ∀ p ∈ S, p ∣ n) := by
    ext S
    simp only [mem_powersetCard, mem_filter, subset_iff]
    aesop
  rw [degreeTerm, hset, sum_filter]
  apply sum_congr rfl
  intro S hS
  have hd := prod_dvd_iff_forall (s := S) (p := id) (n := n)
    (fun p hpS => hp p ((mem_powersetCard.mp hS).1 hpS)) (fun _ _ _ _ h => h)
  simpa only [id_eq] using (if_congr hd.symm rfl rfl :
    (if (∀ p ∈ S, id p ∣ n) then ∏ p ∈ S, s p else 0) =
      (if (∏ p ∈ S, id p) ∣ n then ∏ p ∈ S, s p else 0))

private lemma degree_errors {N : ℕ → ℕ+} {r d : ℕ}
    (counts : CountData N r) (data : MarkData N d) (v : MarkVector d)
    (s : ℕ → ℕ → ℂ) (hs : ∀ j p, ‖s j p‖ ≤ 2) (k : ℕ) :
    Tendsto (fun j => ∫ n, degreeTerm (countBinsUnion (counts.bins j)) k (s j) n *
      (deletedMarkPhase (N j) (counts.bins j) (data.marks j) v n - gaussianFactor v data.covariance)
        ∂μ (N j)) atTop (𝓝 0) := by
  classical
  let B := fun j => countBinsUnion (counts.bins j)
  let t := fun j => (B j).powersetCard k
  let ι := fun j => ↥(t j)
  let e (j : ℕ) (S : ι j) (i : Fin k) : ↥(B j) :=
    ⟨S.val.orderEmbOfFin (mem_powersetCard.mp S.property).2 i,
      (mem_powersetCard.mp S.property).1 (orderEmbOfFin_mem _ _ _)⟩
  have himage (j : ℕ) (S : ι j) : univ.image (fun i => (e j S i : ℕ)) = S.val := by
    ext p
    rw [mem_image]
    simp only [mem_univ, true_and]
    rw [← SetLike.mem_coe, ← range_orderEmbOfFin S.val (mem_powersetCard.mp S.property).2]
    rfl
  have hinj (j : ℕ) (S : ι j) : Function.Injective (e j S) := by
    intro a b hab
    have hv := congrArg (fun p : ↥(B j) => (p : ℕ)) hab
    exact (S.val.orderEmbOfFin (mem_powersetCard.mp S.property).2).injective hv
  have he (j : ℕ) : Function.Injective (e j) := by
    intro S T h
    apply Subtype.ext
    rw [← himage j S, ← himage j T, h]
  let w (j : ℕ) (S : ι j) := ∏ p ∈ S.val, s j p
  have hw (j : ℕ) (S : ι j) : ‖w j S‖ ≤ (2 : ℝ)^k := by
    dsimp only [w]
    rw [norm_prod, ← (mem_powersetCard.mp S.property).2, ← prod_const]
    exact Finset.prod_le_prod₀ (fun p _ => norm_nonneg (s j p)) (fun p _ => hs j p)
  have ht := weighted_divisor_errors counts data v k (fun j => @univ (ι j) _)
    e (fun j => (he j).injOn) (fun j S _ => hinj j S) w (2 ^ k) (by positivity)
    (fun j S _ => hw j S)
  refine ht.congr' (Eventually.of_forall fun j => ?_)
  simp_rw [degreeTerm_eq_selection _ _ _ (fun _ hp => countBinPrime counts hp)]
  rw [integral_selection_sum]
  change (∑ S : ι j, w j S * divisorError (N j) (∏ i, (e j S i : ℕ)) _ _) = _
  have hprod (S : ι j) : (∏ i, (e j S i : ℕ)) = ∏ p ∈ S.val, p := by
    rw [← himage j S]
    exact (prod_image (f := id) (g := fun i => (e j S i : ℕ))
      (Subtype.val_injective.comp (hinj j S)).injOn).symm
  simp_rw [hprod, w]
  exact (t j).sum_coe_sort (fun S =>
    (∏ p ∈ S, s j p) * divisorError (N j) (∏ p ∈ S, p)
      (deletedMarkPhase (N j) (counts.bins j) (data.marks j) v) (gaussianFactor v data.covariance))

private lemma sum_degreeTerm (B : Finset ℕ) (s : ℕ → ℂ) (n : ℕ) :
    (∑ k ∈ range (B.card + 1), degreeTerm B k s n) =
      ∏ p ∈ B.filter (· ∣ n), (1 + s p) := by
  classical
  let F := B.filter (· ∣ n)
  have hzero (k : ℕ) (hk : F.card < k) : degreeTerm B k s n = 0 := by
    change ∑ S ∈ F.powersetCard k, ∏ p ∈ S, s p = 0
    rw [powersetCard_eq_empty.mpr hk, sum_empty]
  rw [Finset.prod_one_add, powerset_card_biUnion]
  rw [sum_biUnion]
  · exact (sum_subset (range_mono (Nat.succ_le_succ (card_filter_le _ _)))
      fun k _ hk => hzero k (by simpa using hk)).symm
  · intro a _ b _ hab
    exact disjoint_left.mpr fun S ha hb =>
      hab ((mem_powersetCard.mp ha).2.symm.trans (mem_powersetCard.mp hb).2)

theorem oneSite_characteristic : characteristicStatement := by
  classical
  intro N r d counts data θ v
  let B := fun j => countBinsUnion (counts.bins j)
  let s := fun j p => phase (primeAngle (counts.bins j) θ p) - 1
  let c := gaussianFactor v data.covariance
  let f := fun j => deletedMarkPhase (N j) (counts.bins j) (data.marks j) v
  let g := fun j n => phase ⟪v, centeredMarkSum (N j) (data.marks j) n⟫
  let W := fun j n => phase (countAngle (counts.bins j) θ n)
  let err := fun j k => ∫ n, degreeTerm (B j) k (s j) n * (f j n - c) ∂μ (N j)
  have hs j p : ‖s j p‖ ≤ 2 := by
    exact (norm_sub_le _ _).trans_eq (by rw [norm_phase, norm_one]; norm_num)
  obtain ⟨C, hC⟩ := counts.mass_bounded
  have hdom j k : ‖err j k‖ ≤ (1 + ‖c‖) * ((2 * C)^k / (k.factorial : ℝ)) := by
    let maj := fun n => ∑ S ∈ ((B j).filter (· ∣ n)).powersetCard k, ∏ p ∈ S, ‖s j p‖
    calc
      _ ≤ ∫ n, (1 + ‖c‖) * maj n ∂μ (N j) := by
        apply norm_integral_le_of_norm_le (integrable_uniformPrefix (N j) _)
        filter_upwards with n
        rw [norm_mul, mul_comm (1 + ‖c‖)]
        gcongr
        · exact (norm_sum_le _ _).trans (sum_le_sum fun S _ => by rw [norm_prod])
        · exact (norm_sub_le _ _).trans_eq (by rw [show ‖f j n‖ = 1 from norm_phase _])
      _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (oneSite_degreeAbsoluteBound counts C hC j k (s j) (hs j))
          (by positivity)
  have hseries : Tendsto (fun j => ∑' k, err j k) atTop (𝓝 0) := by
    simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence
      ((Real.summable_pow_div_factorial (2 * C)).mul_left (1 + ‖c‖))
      (degree_errors counts data v s hs) (Eventually.of_forall hdom)
  have hdelete : Tendsto (fun j => ∫ n, W j n * (f j n - c) ∂μ (N j)) atTop (𝓝 0) := by
    refine hseries.congr' (Eventually.of_forall fun j => ?_)
    rw [tsum_eq_sum (s := range ((B j).card + 1))]
    · unfold err
      rw [← integral_finsetSum _ (fun _ _ => integrable_uniformPrefix (N j) _)]
      congr 1
      funext n
      dsimp only [W]
      rw [← sum_mul, sum_degreeTerm, phase_countAngle _ _ (counts.disjoint_bins j)]
      congr 1
      apply prod_congr rfl
      intro p _
      dsimp only [s]
      ring
    · intro k hk
      have hlt : (B j).card < k := by simpa using hk
      have hx n : degreeTerm (B j) k (s j) n = 0 := by
        rw [degreeTerm, powersetCard_eq_empty.mpr ((card_filter_le _ _).trans_lt hlt), sum_empty]
      simp [err, hx]
  have hrestore : Tendsto (fun j => ∫ n, W j n * (g j n - f j n) ∂μ (N j)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have ht := (MarkData.delete_count_marks counts data).2.const_mul ‖v‖
    simp only [mul_zero] at ht
    refine squeeze_zero (fun j => norm_nonneg _) (fun j => ?_) ht
    rw [← integral_const_mul]
    apply norm_integral_le_of_norm_le (integrable_uniformPrefix (N j) _)
    filter_upwards with n
    rw [norm_mul, show ‖W j n‖ = 1 from norm_phase _, one_mul]
    refine (phase_sub_le _ _).trans ?_
    rw [← inner_sub_right]
    exact norm_inner_le_norm _ _
  have h := hdelete.add hrestore
  simp only [add_zero] at h
  refine h.congr' (Eventually.of_forall fun j => ?_)
  dsimp only
  rw [show (fun n => phase (countAngle (counts.bins j) θ n +
      ⟪v, MarksSpec.centeredMarkSum (N j) (data.marks j) n⟫)) = (fun n => W j n * g j n)
      by funext n; exact phase_add _ _]
  rw [integrated_difference, ← integral_add (integrable_uniformPrefix (N j) _)
    (integrable_uniformPrefix (N j) _)]
  congr 1
  funext n
  change W j n * (f j n - c) + W j n * (g j n - f j n) = W j n * (g j n - c)
  ring

end

end ShiftLimits

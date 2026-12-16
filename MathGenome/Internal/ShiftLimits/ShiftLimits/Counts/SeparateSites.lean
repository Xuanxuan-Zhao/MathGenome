import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Counts.SeparateSites
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Mixing.MixedMean
import MathGenome.Internal.ShiftLimits.ShiftLimits.Counts.MarkPhase

import MathGenome.Internal.ShiftLimits.ShiftLimits.Mixing.MixedMean
open Filter Finset
open scoped BigOperators Topology

namespace ShiftLimits.Counts.SeparateSites

noncomputable section

private theorem norm_prod_sub_le_sum {ι : Type*} (s : Finset ι) (f g : ι → ℂ)
    (hf : ∀ i, ‖f i‖ ≤ 1) (hg : ∀ i, ‖g i‖ ≤ 1) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤ ∑ i ∈ s, ‖f i - g i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hprod : ‖∏ a ∈ s, g a‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun a _ ↦ hg a)
    simp only [prod_insert hi, sum_insert hi]
    let x := ∏ a ∈ s, f a
    let y := ∏ a ∈ s, g a
    calc
      ‖f i * x - g i * y‖ = ‖(f i - g i) * y + f i * (x - y)‖ := by
        congr 1
        ring
      _ ≤ ‖f i - g i‖ * ‖y‖ + ‖f i‖ * ‖x - y‖ := by
        simpa only [norm_mul] using norm_add_le ((f i - g i) * y) (f i * (x - y))
      _ ≤ ‖f i - g i‖ + ∑ a ∈ s, ‖f a - g a‖ :=
        add_le_add (mul_le_of_le_one_right (norm_nonneg _) hprod)
          ((mul_le_of_le_one_left (norm_nonneg _) (hf i)).trans ih)

private theorem norm_mean_sub_le_average (N : ℕ) (f g : ℕ → ℂ) :
    ‖Phase.mean N f - Phase.mean N g‖ ≤
      ValuationCostSpec.average N (fun n ↦ ‖f n - g n‖) := by
  simp only [Phase.mean, ValuationCostSpec.average, ← sub_div, ← sum_sub_distrib, norm_div,
    Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (Nat.cast_nonneg N)

private theorem norm_mean_le_one (N : ℕ+) (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) :
    ‖Phase.mean N f‖ ≤ 1 := by
  rw [Phase.mean, norm_div, Complex.norm_natCast, div_le_iff₀ (by exact_mod_cast N.pos),
    one_mul]
  calc
    _ ≤ ∑ _n ∈ Icc 1 (N : ℕ), (1 : ℝ) := norm_sum_le_of_le _ (fun n _ ↦ hf n)
    _ = _ := by simp

private theorem mean_mul (N : ℕ) (c : ℂ) (f : ℕ → ℂ) :
    Phase.mean N (fun n ↦ c * f n) = c * Phase.mean N f := by
  simp only [Phase.mean, ← mul_sum, mul_div_assoc]

private theorem zeroExtend_norm_le_one (a : Phase) (n : ℤ) : ‖a.zeroExtend n‖ ≤ 1 := by
  by_cases hn : 0 < n
  · simp [Phase.zeroExtend_of_pos _ hn]
  · simp [Phase.zeroExtend_of_nonpos _ (le_of_not_gt hn)]

theorem separate_sites_conditional (mixed : Mixing.MixedMeanSpec.mixedMean) :
    SeparateSitesSpec.separateSites := by
  intro N r d k C M h θ t outside hh
  let a (j : ℕ) (i : Fin k) := MarkPhaseSpec.phase C M (θ i) (t i) j
  let c (j : ℕ) (i : Fin k) : ℂ := MarkPhaseSpec.centering M (t i) j
  let F (j : ℕ) (i : Fin k) (b : ℤ) (n : ℕ) : ℂ :=
    MarkPhaseSpec.fourierValue (θ i) (t i)
      (MarksSpec.shiftedCountMarks (N j) (C.bins j) (M.marks j) (outside j) n b)
  let G (j : ℕ) (i : Fin k) (b : ℤ) (n : ℕ) : ℂ :=
    c j i * (a j i).zeroExtend ((n : ℤ) + b)
  have hF j i b n : ‖F j i b n‖ ≤ 1 := (Circle.norm_coe _).le
  have hc j i : ‖c j i‖ = 1 := Circle.norm_coe _
  have hG j i b n : ‖G j i b n‖ ≤ 1 := by
    rw [show G j i b n = _ from rfl, norm_mul, hc, one_mul]
    exact zeroExtend_norm_le_one _ _
  have herror (i : Fin k) (b : ℤ) :
      Tendsto (fun j ↦ ValuationCostSpec.average (N j)
        (fun n ↦ ‖G j i b n - F j i b n‖)) atTop (𝓝 0) :=
    MarkPhase.shiftedMeanError_tendsto C M (θ i) (t i) b outside

  -- The error in a joint test is bounded by the sum of the site errors.
  have hjoint : Tendsto (fun j ↦
      Phase.mean (N j) (fun n ↦ ∏ i, G j i (h i) n) -
      Phase.mean (N j) (fun n ↦ ∏ i, F j i (h i) n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (g := fun j ↦ ∑ i, ValuationCostSpec.average (N j)
      (fun n ↦ ‖G j i (h i) n - F j i (h i) n‖)) (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) ?_
    · refine (norm_mean_sub_le_average _ _ _).trans ?_
      unfold ValuationCostSpec.average
      simp only [← sum_div]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      rw [sum_comm]
      exact sum_le_sum (fun n _ ↦ norm_prod_sub_le_sum _ _ _ (fun i ↦ hG j i (h i) n)
        (fun i ↦ hF j i (h i) n))
    · simpa only [sum_const_zero] using
        (tendsto_finsetSum univ (fun i _ ↦ herror i (h i)))

  have hmarginals : Tendsto (fun j ↦
      (∏ i, Phase.mean (N j) (G j i 0)) -
       ∏ i, Phase.mean (N j) (F j i 0)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (g := fun j ↦ ∑ i, ValuationCostSpec.average (N j)
      (fun n ↦ ‖G j i 0 n - F j i 0 n‖)) (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) ?_
    · refine (norm_prod_sub_le_sum _ _ _
        (fun i ↦ norm_mean_le_one _ _ (hG j i 0))
        (fun i ↦ norm_mean_le_one _ _ (hF j i 0))).trans ?_
      exact sum_le_sum (fun i _ ↦ norm_mean_sub_le_average _ _ _)
    · simpa only [sum_const_zero] using (tendsto_finsetSum univ (fun i _ ↦ herror i 0))

  have hrow (i : Fin k) : Phase.RowConditions (fun j ↦ (N j : ℕ)) (fun j ↦ a j i) :=
    MarkPhase.rowConditions C M (θ i) (t i)
  have hexcess := mixed (fun j ↦ (N j : ℕ)) a h (fun j ↦ (N j).pos) C.cutoff_tendsto hh
    (fun i ↦ (hrow i).2.2.1) (fun i ↦ (hrow i).2.2.2)

  -- Each deterministic center appears once on both sides of the factorization.
  have hmixed : Tendsto (fun j ↦
      Phase.mean (N j) (fun n ↦ ∏ i, G j i (h i) n) -
      ∏ i, Phase.mean (N j) (G j i 0)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine (tendsto_zero_iff_norm_tendsto_zero.mp hexcess).congr (fun j ↦ ?_)
    have hzero (i : Fin k) : Phase.mean (N j) (G j i 0) =
        c j i * Phase.mean (N j) (a j i).toArithmeticSequence := by
      rw [← mean_mul]
      unfold Phase.mean
      congr 1
      apply sum_congr rfl
      intro n hn
      have hnpos : (0 : ℤ) < n := by
        have := (mem_Icc.mp hn).1
        omega
      simp [G, Phase.zeroExtend_of_pos _ hnpos]
    simp only [hzero, G, prod_mul_distrib, mean_mul, ← mul_sub, norm_mul, norm_prod, hc,
      prod_const_one, one_mul, ExcessSpec.excess, Phase.mixedShiftAverage]
  change Tendsto (fun j ↦ Phase.mean (N j) (fun n ↦ ∏ i, F j i (h i) n) -
    ∏ i, Phase.mean (N j) (F j i 0)) atTop (𝓝 0)
  have hfinal := (hmixed.sub hjoint).add hmarginals
  simp only [sub_zero, add_zero] at hfinal
  refine hfinal.congr (fun j ↦ ?_)
  ring

end

end ShiftLimits.Counts.SeparateSites

theorem _root_.«ShiftLimits».«Counts».«SeparateSites».«separate_sites» : _root_.«ShiftLimits».«SeparateSitesSpec».«separateSites» :=
  @_root_.«ShiftLimits».«Counts».«SeparateSites».«separate_sites_conditional» (@_root_.«ShiftLimits».«Mixing».«MixedMean».«mixed_mean»)

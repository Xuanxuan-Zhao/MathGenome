import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Counts.MarkPhase
import MathGenome.Internal.ShiftLimits.ShiftLimits.Counts.MarkCovariance
import MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.ValuationCost
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.LiminfLimsup

open Filter Finset
open scoped BigOperators Topology RealInnerProductSpace

namespace ShiftLimits.MarkPhase

noncomputable section

open MarkPhaseSpec (primeValue centering fourierValue error cost)
open ValuationCostSpec (average indicatorCost indicatorError)

abbrev phase := @MarkPhaseSpec.phase

variable {N : ℕ → ℕ+} {r d : ℕ}
variable (C : CountData N r) (M : MarkData N d) (θ : Fin r → ℝ) (t : MarkVector d)

theorem phase_apply_prime : MarkPhaseSpec.primeStatement := by
  intro N r d C M θ t j p hp
  exact Phase.ofPrimeValues_apply_prime _ _ hp

private theorem mem_primesUpTo {n p : ℕ} :
    p ∈ primesUpTo n ↔ p.Prime ∧ p ≤ n := by
  simp [primesUpTo, MarksSpec.primesUpTo, and_comm]

private theorem primesUpTo_eq_valuation (n : ℕ) :
    primesUpTo n = ValuationCostSpec.primesUpTo n := by
  ext p
  simp only [mem_primesUpTo, ValuationCostSpec.primesUpTo, mem_filter, mem_Icc]
  exact ⟨fun h => ⟨⟨h.1.one_lt.le, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩

private theorem binsUnion_subset (j : ℕ) :
    countBinsUnion (C.bins j) ⊆ primesUpTo (N j) := by
  intro p hp
  obtain ⟨a, _, ha⟩ := mem_biUnion.mp hp
  obtain ⟨hp, _, hle⟩ := C.prime_mem j a p ha
  exact mem_primesUpTo.mpr ⟨hp, hle⟩

private theorem norm_circle_sub_le (z w : Circle) : ‖(z : ℂ) - (w : ℂ)‖ ≤ 2 := by
  simpa only [Circle.norm_coe, one_add_one_eq_two] using norm_sub_le (z : ℂ) (w : ℂ)

private theorem primeConvergence : Phase.PrimeConvergence (phase C M θ t) := by
  intro p hp
  have hcut := M.cutoff_tendsto.eventually_ge_atTop p
  have hangle :
      Tendsto (fun j => if p ≤ (N j : ℕ) then ⟪t, M.marks j p⟫ else 0) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun j => (↑((primesUpTo (N j)).sup
      (fun q => ‖⟪t, M.marks j q⟫‖₊)) : ℝ)) ?_ (MarkData.max_directionalMark_tendsto M t)
    filter_upwards [hcut] with j hj
    rw [ite_eq_left hj]
    exact NNReal.coe_le_coe.mpr
      (le_sup (f := fun q => ‖⟪t, M.marks j q⟫‖₊) (mem_primesUpTo.mpr ⟨hp, hj⟩))
  have hExp := (Circle.exp.continuous.continuousAt.tendsto.comp hangle)
  rw [Circle.exp_zero] at hExp
  apply hExp.congr'
  filter_upwards [hcut, C.threshold_tendsto.eventually_ge_atTop (p : ℝ)] with j hj hy
  have hbin (a : Fin r) : p ∉ C.bins j a :=
    fun hm => (not_lt_of_ge hy) (C.prime_mem j a p hm).2.1
  simp [phase_apply_prime C M θ t j p hp, primeValue, hj, hbin]

private theorem squared_distance_le (x y : ℝ) (b : Prop) [Decidable b] (hx : ¬b → x = 0) :
    ‖(Circle.exp (x + y) : ℂ) - 1‖ ^ 2 ≤ (if b then 8 else 0) + 2 * y ^ 2 := by
  have hy : ‖(Circle.exp y : ℂ) - 1‖ ≤ ‖y‖ := by
    simpa only [Circle.coe_exp, mul_comm] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := y)
  by_cases hb : b
  · simp only [ite_eq_left hb]
    calc
      _ ≤ (2 : ℝ) ^ 2 := by
        apply pow_le_pow_left₀ (norm_nonneg _) _ 2
        simpa only [Circle.coe_one] using norm_circle_sub_le (Circle.exp (x + y)) 1
      _ ≤ _ := by nlinarith [sq_nonneg y]
  · rw [hx hb, zero_add, ite_eq_right hb, zero_add]
    have hs := pow_le_pow_left₀ (norm_nonneg _) hy 2
    rw [Real.norm_eq_abs, sq_abs] at hs
    nlinarith [sq_nonneg y]

theorem delta_le : MarkPhaseSpec.distanceStatement := by
  intro N r d C M θ t j
  classical
  let B := countBinsUnion (C.bins j)
  rw [Phase.delta, ← ValuationCostSpec.primesUpTo, ← primesUpTo_eq_valuation]
  calc
    _ ≤ ∑ p ∈ primesUpTo (N j),
        ((if p ∈ B then 8 else 0) + 2 * ⟪t, M.marks j p⟫ ^ 2) / (p : ℝ) := by
      apply sum_le_sum
      intro p hp
      have ⟨hprime, hle⟩ := mem_primesUpTo.mp hp
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [Phase.one_eval, Circle.coe_one, phase_apply_prime C M θ t j p hprime,
        primeValue, ite_eq_left hle]
      apply squared_distance_le
      intro hb
      apply sum_eq_zero
      intro a _
      apply ite_eq_right
      exact fun ha => hb (mem_biUnion.mpr ⟨a, mem_univ _, ha⟩)
    _ = _ := by
      simp only [add_div, sum_add_distrib, mul_div_assoc, ← mul_sum,
        MarksSpec.reciprocalPrimeMass]
      congr 1
      rw [← sum_subset (binsUnion_subset C j)
        (fun p _ hp => by rw [ite_eq_right hp, zero_div] : ∀ p ∈ primesUpTo (N j), p ∉ B →
          (if p ∈ B then (8 : ℝ) else 0) / p = 0)]
      rw [mul_sum]
      apply sum_congr rfl
      intro p hp
      rw [ite_eq_left hp, mul_one_div]

theorem rowConditions : MarkPhaseSpec.rowStatement := by
  intro N r d C M θ t
  refine ⟨fun j => (N j).pos, C.cutoff_tendsto, primeConvergence C M θ t, ?_⟩
  obtain ⟨A, hA⟩ := C.mass_bounded
  obtain ⟨B, hB⟩ := (MarkData.directional_secondMoment_tendsto M t).bddAbove_range
  refine ⟨8 * A + 2 * B, fun j => (delta_le C M θ t j).trans ?_⟩
  exact add_le_add (mul_le_mul_of_nonneg_left (hA j) (by norm_num))
    (mul_le_mul_of_nonneg_left (hB (Set.mem_range_self j)) (by norm_num))

private theorem exp_sum {ι : Type*} (S : Finset ι) (f : ι → ℝ) :
    Circle.exp (∑ p ∈ S, f p) = ∏ p ∈ S, Circle.exp (f p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hp ih => rw [sum_insert hp, prod_insert hp, Circle.exp_add, ih]

private theorem fourierValue_eq (j n : ℕ) :
    (fourierValue θ t (countVector (C.bins j) n,
      centeredMarkSum (N j) (M.marks j) n) : ℂ) =
      (centering M t j : ℂ) *
        ∏ p ∈ primesUpTo (N j), if p ∣ n then (phase C M θ t j p : ℂ) else 1 := by
  let S := primesUpTo (N j)
  have hc (a : Fin r) : θ a * (countVector (C.bins j) n a : ℝ) =
      ∑ p ∈ S, if p ∣ n then (if p ∈ C.bins j a then θ a else 0) else 0 := by
    have hsub : C.bins j a ⊆ S := fun p hp =>
      binsUnion_subset C j (mem_biUnion.mpr ⟨a, mem_univ _, hp⟩)
    rw [← sum_subset hsub (fun p _ hp => by simp [hp])]
    simp only [countVector, MarksSpec.countVector, MarksSpec.primeCount, Nat.cast_sum, mul_sum]
    apply sum_congr rfl
    intro p hp
    by_cases hd : p ∣ n <;> simp [hp, hd]
  have hsum : (∑ a, θ a * (countVector (C.bins j) n a : ℝ)) +
      ⟪t, centeredMarkSum (N j) (M.marks j) n⟫ =
      -(∑ p ∈ S, ⟪t, M.marks j p⟫ / (p : ℝ)) +
        ∑ p ∈ S, if p ∣ n then ((∑ a, if p ∈ C.bins j a then θ a else 0) +
          ⟪t, M.marks j p⟫) else 0 := by
    simp_rw [hc]
    rw [sum_comm]
    simp only [centeredMarkSum, MarksSpec.centeredMarkSum, inner_sum, real_inner_smul_right]
    rw [← sum_neg_distrib, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    by_cases hd : p ∣ n <;> simp [hd] <;> ring
  simp only [fourierValue, hsum, Circle.exp_add, centering]
  rw [exp_sum, Circle.coe_mul]
  congr 1
  change Circle.coeHom (∏ p ∈ S, Circle.exp _) = _
  rw [map_prod]
  apply prod_congr rfl
  intro p hp
  obtain ⟨hprime, hle⟩ := mem_primesUpTo.mp hp
  change ((Circle.exp _ : Circle) : ℂ) = _
  by_cases hd : p ∣ n
  · rw [ite_eq_left hd, ite_eq_left hd, phase_apply_prime C M θ t j p hprime, primeValue,
      ite_eq_left hle]
  · simp [hd]

open private phase_as_product from MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.ValuationCost in
private theorem error_eq_indicatorError (j n : ℕ)
    (outside : ℤ → PrimeCountVector r × MarkVector d) (hn : n ∈ Icc 1 (N j : ℕ)) :
    error C M θ t j outside (n : ℤ) =
      indicatorError (primesUpTo (N j)) (phase C M θ t j) n := by
  obtain ⟨hl, hu⟩ := mem_Icc.mp hn
  have hl' : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hl
  have hu' : (n : ℤ) ≤ ((N j : ℕ) : ℤ) := by exact_mod_cast hu
  rw [error, Phase.zeroExtend_of_pos _ (by omega),
    MarksSpec.extendObservation, ite_eq_left ⟨hl', hu'⟩, Int.toNat_natCast,
    fourierValue_eq C M θ t j n, ← mul_sub, norm_mul, Circle.norm_coe, one_mul,
    phase_as_product (phase C M θ t j) _ _ hn, ← primesUpTo_eq_valuation]
  rfl

theorem meanError_le : MarkPhaseSpec.meanErrorStatement := by
  intro N r d C M θ t j outside
  have he :
      average (N j) (fun n => error C M θ t j outside n) =
        average (N j) (indicatorError (primesUpTo (N j)) (phase C M θ t j)) := by
    unfold average
    congr 1
    exact sum_congr rfl (fun n hn => error_eq_indicatorError C M θ t j n outside hn)
  rw [he]
  exact ValuationCost.indicatorMeanError _ _ _ (N j).pos
    (fun _ hp => (mem_primesUpTo.mp hp).1)

private theorem error_le_two (j : ℕ) (outside : ℤ → PrimeCountVector r × MarkVector d)
    (n : ℤ) : error C M θ t j outside n ≤ 2 := by
  have hphase : ‖(phase C M θ t j).zeroExtend n‖ ≤ 1 := by
    by_cases hn : 0 < n
    · simp [Phase.zeroExtend_of_pos _ hn]
    · simp [Phase.zeroExtend_of_nonpos _ (le_of_not_gt hn)]
  unfold error
  refine (norm_sub_le _ _).trans ?_
  simpa only [norm_mul, Circle.norm_coe, one_mul, ← one_add_one_eq_two] using
    add_le_add_left hphase 1

theorem shiftedMeanError_le : MarkPhaseSpec.shiftedMeanErrorStatement := by
  intro N r d C M θ t j h outside
  have hend := ValuationCost.endpointMeanError (N j) h (error C M θ t j outside) 2 (N j).pos
    (fun _ => norm_nonneg _) (error_le_two C M θ t j outside)
  have hu := (abs_le.mp hend).2
  have hm := meanError_le C M θ t j outside
  linarith

theorem cost_tendsto : MarkPhaseSpec.costTendstoStatement := by
  intro N r d C M θ t
  let f (j p : ℕ) : ℝ := if p ∈ primesUpTo (N j) then
    ‖1 - (phase C M θ t j p : ℂ)‖ / ((p : ℝ) * ((p : ℝ) - 1)) else 0
  have hsum : ∀ j, (∑' p, f j p) = cost C M θ t j := by
    intro j
    rw [tsum_eq_sum (s := primesUpTo (N j)) (fun p hp => ite_eq_right hp)]
    exact sum_congr rfl (fun p hp => ite_eq_left hp)
  have hpoint (p : ℕ) : Tendsto (fun j => f j p) atTop (𝓝 0) := by
    by_cases hp : p.Prime
    · have hco : Tendsto (fun j => (phase C M θ t j p : ℂ)) atTop (𝓝 (1 : ℂ)) :=
        continuous_subtype_val.continuousAt.tendsto.comp (primeConvergence C M θ t p hp)
      have hnorm := ((tendsto_const_nhds (x := (1 : ℂ))).sub hco).norm.div_const
        ((p : ℝ) * ((p : ℝ) - 1))
      simp only [sub_self, norm_zero, zero_div] at hnorm
      apply hnorm.congr'
      filter_upwards [M.cutoff_tendsto.eventually_ge_atTop p] with j hj
      exact (ite_eq_left (mem_primesUpTo.mpr ⟨hp, hj⟩)).symm
    · simp [f, mem_primesUpTo, hp]
  have hmajor : Summable (fun p : ℕ => 4 * (1 / (p : ℝ) ^ 2)) :=
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ))).mul_left 4
  have hbound (j p : ℕ) : ‖f j p‖ ≤ 4 * (1 / (p : ℝ) ^ 2) := by
    by_cases hp : p ∈ primesUpTo (N j)
    · have hp₂ : (2 : ℝ) ≤ p := by
        exact_mod_cast (mem_primesUpTo.mp hp).1.two_le
      have hden : 0 < (p : ℝ) * ((p : ℝ) - 1) := mul_pos (by linarith) (by linarith)
      rw [show f j p = _ by exact ite_eq_left hp, Real.norm_of_nonneg (by positivity)]
      calc
        _ ≤ 2 / ((p : ℝ) * ((p : ℝ) - 1)) := by
          apply div_le_div_of_nonneg_right _ hden.le
          simpa only [Circle.coe_one] using norm_circle_sub_le 1 (phase C M θ t j p)
        _ ≤ _ := by
          rw [mul_one_div, div_le_div_iff₀ hden (by positivity)]
          nlinarith [mul_nonneg (show 0 ≤ (p : ℝ) by positivity)
            (show 0 ≤ (p : ℝ) - 2 by linarith)]
    · rw [show f j p = 0 from ite_eq_right hp, norm_zero]
      positivity
  simpa only [hsum, tsum_zero] using
    tendsto_tsum_of_dominated_convergence (g := fun _ => 0) hmajor hpoint
      (Eventually.of_forall hbound)

theorem shiftedMeanError_tendsto : MarkPhaseSpec.shiftedMeanErrorTendstoStatement := by
  intro N r d C M θ t h outside
  refine squeeze_zero (fun j => div_nonneg (sum_nonneg (fun _ _ => norm_nonneg _)) (by positivity))
    (fun j => shiftedMeanError_le C M θ t j h (outside j)) ?_
  have hend := (tendsto_const_div_atTop_nhds_zero_nat (2 * (h.natAbs : ℝ))).comp C.cutoff_tendsto
  simpa only [Function.comp_apply, add_zero] using (cost_tendsto C M θ t).add hend

end

end ShiftLimits.MarkPhase

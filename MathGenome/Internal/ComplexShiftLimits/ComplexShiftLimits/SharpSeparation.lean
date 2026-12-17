import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.BoundedSeparation
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.RoughSeparation
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.SharpSeparation
import Batteries.Tactic.OpenPrivate

open Filter

namespace ComplexShiftLimits

open Companion
open LocalUniformity

open private twistPhase_eq_at_rough_prime from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.PhaseModelBridge

private theorem zeroPair_conductor : ModelSpec.zeroPair.xi.character.conductor = 1 :=
  ModelSpec.zeroPair.xi.primitive

private theorem roughPairDistance_le_delta (X t : ℝ) (ψ : ResidueSpec.ModelCharacter)
    (hX : ModelSpec.LargeScale X)
    (ha : AnalyticDataSpec.AdmissiblePair X ⟨ModelSpec.zeroPair.xi, t⟩)
    (hb : AnalyticDataSpec.AdmissiblePair X ⟨ψ, 0⟩) :
    AnalyticDataSpec.roughPairDistance X ⟨ModelSpec.zeroPair.xi, t⟩ ⟨ψ, 0⟩ ≤
      ShiftSpec.delta ⌊X⌋₊ (ShiftSpec.twist t) (ResidueSpec.characterStar ψ) := by
  have htrivial := ShiftLimits.Phase.characterStar_of_conductor_one _ zeroPair_conductor
  have hzero : ShiftSpec.twist 0 = 1 := by
    apply ShiftLimits.Phase.ext_on_primes
    intro p _
    change Circle.exp (0 * Real.log (p : ℝ)) = 1
    simp
  unfold AnalyticDataSpec.roughPairDistance AnalyticDataSpec.roughDistance
    AnalyticDataSpec.roughPrimeDistance ShiftSpec.delta ShiftLimits.Phase.delta
  change (∑ p ∈ (primesUpTo X).filter (fun p : ℕ => AnalyticDataSpec.roughCutoff X < (p : ℝ)),
      ‖LocalUniformity.characterTwist ModelSpec.zeroPair.xi.character t p -
        LocalUniformity.characterTwist ψ.character 0 p‖ ^ 2 / (p : ℝ)) ≤
    ∑ p ∈ primesUpTo X,
      ‖(ShiftSpec.twist t p : ℂ) - (ResidueSpec.characterStar ψ p : ℂ)‖ ^ 2 / (p : ℝ)
  calc
    _ = ∑ p ∈ (primesUpTo X).filter (fun p : ℕ => AnalyticDataSpec.roughCutoff X < (p : ℝ)),
        ‖(ShiftSpec.twist t p : ℂ) - (ResidueSpec.characterStar ψ p : ℂ)‖ ^ 2 / (p : ℝ) := by
      apply Finset.sum_congr rfl
      intro p hp
      obtain ⟨hp, hrough⟩ := Finset.mem_filter.mp hp
      have hprime := (Finset.mem_filter.mp hp).2
      have ha' := twistPhase_eq_at_rough_prime hX ha hprime hrough
      have hb' := twistPhase_eq_at_rough_prime hX hb hprime hrough
      change (AnalyticDataSpec.twistPhase ModelSpec.zeroPair.xi t).toArithmeticSequence p = _ at ha'
      change (AnalyticDataSpec.twistPhase ψ 0).toArithmeticSequence p = _ at hb'
      rw [← ha', ← hb']
      unfold AnalyticDataSpec.twistPhase
      rw [show ResidueSpec.characterStar ModelSpec.zeroPair.xi = 1 from htrivial,
        hzero, one_mul, mul_one]
      rfl
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun p _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg p))

theorem sharpFrequencySeparation : SharpSeparationSpec.sharpFrequencySeparationStatement := by
  intro ψ M u C hM hu hdist
  have hloglog : Tendsto (fun j => AnalyticDataSpec.logLog (M j)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hM)
  have hcond : ∀ᶠ j in atTop,
      (ψ.character.conductor : ℝ) ≤ Real.sqrt (AnalyticDataSpec.roughCutoff (M j)) := by
    filter_upwards [hloglog.eventually_ge_atTop (ψ.character.conductor : ℝ)] with j hj
    apply Real.le_sqrt_of_sq_le
    have hq : 0 ≤ (ψ.character.conductor : ℝ) := Nat.cast_nonneg _
    have hsq : (ψ.character.conductor : ℝ) ^ 2 ≤ AnalyticDataSpec.logLog (M j) ^ 2 := by
      gcongr
    exact hsq.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  have hsep := hM.eventually (RoughSeparation.separation (C + 1))
  have hagree : ∀ᶠ j in atTop, ModelSpec.zeroPair.xi = ψ ∧ |u j| < 1 := by
    filter_upwards [hsep, hcond, hloglog.eventually_ge_atTop C,
      hM.eventually_ge_atTop 1, hM.eventually_ge_atTop (Real.exp 1)] with j hj hq hC hM1 hX
    have hheight : |u j| ≤ AnalyticDataSpec.height (M j) :=
      (hu j).trans (Real.rpow_le_rpow_of_exponent_le hM1 hC)
    have ha : AnalyticDataSpec.AdmissiblePair (M j) ⟨ModelSpec.zeroPair.xi, u j⟩ := by
      refine ⟨?_, hheight⟩
      change (ModelSpec.zeroPair.xi.character.conductor : ℝ) ≤ _
      rw [zeroPair_conductor, Nat.cast_one, Real.one_le_sqrt]
      exact Real.one_le_exp (sq_nonneg _)
    have hb : AnalyticDataSpec.AdmissiblePair (M j) ⟨ψ, 0⟩ := by
      refine ⟨hq, ?_⟩
      simpa only [abs_zero] using (abs_nonneg (u j)).trans hheight
    have hupper := (roughPairDistance_le_delta (M j) (u j) ψ hX ha hb).trans (hdist j)
    have hn : ¬ (ModelSpec.zeroPair.xi ≠ ψ ∨ 1 ≤ |u j|) := by
      intro hd
      have hlower := hj _ _ ha hb (by simpa only [sub_zero] using hd)
      exact (not_le_of_gt (lt_add_one C)) (hlower.trans hupper)
    exact ⟨of_not_not (fun h => hn (Or.inl h)), lt_of_not_ge (fun h => hn (Or.inr h))⟩
  obtain ⟨j, hj, _⟩ := hagree.exists
  have hψ : ψ.character.conductor = 1 := hj ▸ zeroPair_conductor
  refine ⟨hψ, ?_⟩
  have hstar : ResidueSpec.characterStar ψ = 1 :=
    ShiftLimits.Phase.characterStar_of_conductor_one ψ hψ
  obtain ⟨K, _, hK⟩ := boundedFrequencySeparation (max C 1)
    (zero_le_one.trans (le_max_right C 1))
  refine Asymptotics.isBigO_iff.mpr ⟨K, ?_⟩
  filter_upwards [hagree, hM.eventually_ge_atTop 3] with k hk hMk
  have hd : ShiftSpec.delta ⌊M k⌋₊ (ShiftSpec.twist (u k)) 1 ≤ max C 1 :=
    (hstar ▸ hdist k).trans (le_max_left C 1)
  have hlog : 0 < Real.log (M k) := Real.log_pos (by linarith)
  have h := hK (M k) (u k) hMk (hk.2.le.trans (le_max_right C 1)) hd
  simpa only [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlog), div_eq_mul_inv] using
    (le_div_iff₀ hlog).mpr h

end ComplexShiftLimits

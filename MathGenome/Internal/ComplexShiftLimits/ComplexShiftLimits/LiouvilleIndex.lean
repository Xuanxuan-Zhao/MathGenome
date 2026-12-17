import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PrimitiveParts
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.RealCharacter
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.SharpSeparation
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.LiouvilleIndex
import Mathlib.NumberTheory.SumPrimeReciprocals

open Filter ComplexShiftLimits.PrimitiveParts
open ShiftLimits.Phase
open ShiftLimits.SignHarmonicsSpec (liouvillePhase)

namespace ComplexShiftLimits.LiouvilleIndex

abbrev HasSummablePrimeExceptions := LiouvilleIndexSpec.HasSummablePrimeExceptions

private theorem liouville_at_prime {p : ℕ} (hp : p.Prime) :
    liouvillePhase p = -1 := by
  change (-1 : Circle) ^ ArithmeticFunction.cardFactors p = -1
  rw [ArithmeticFunction.cardFactors_apply_prime hp, pow_one]

private theorem circle_neg_one_ne_one : (-1 : Circle) ≠ 1 := by
  intro h
  have hc := congrArg (fun z : Circle => (z : ℂ)) h
  norm_num at hc

private theorem twist_zero : ShiftSpec.twist 0 = 1 := by
  apply ext_on_primes
  intro p _
  change Circle.exp (0 * Real.log (p : ℝ)) = 1
  simp

private theorem conductor_one_of_prime_agreement (ψ : ResidueSpec.ModelCharacter)
    (h : HasSummablePrimeExceptions 1 ψ) : ψ.character.conductor = 1 := by
  classical
  let w (p : ℕ) : ℝ :=
    (if p.Prime ∧ (1 : ShiftSpec.Phase) p ≠ ResidueSpec.characterStar ψ p then (1 : ℝ)
      else 0) / (p : ℝ)
  have hw : Summable w := h
  have hw_nonneg (p : ℕ) : 0 ≤ w p := by
    unfold w
    split_ifs <;> positivity
  let C : ℝ := 4 * ∑' p, w p
  have hbound (N : ℕ) : ShiftSpec.delta N 1 (ResidueSpec.characterStar ψ) ≤ C := by
    unfold ShiftSpec.delta ShiftLimits.Phase.delta
    calc
      _ ≤ ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, 4 * w p := by
        apply Finset.sum_le_sum
        intro p hp
        have hp' := (Finset.mem_filter.mp hp).2
        by_cases he : (1 : ShiftSpec.Phase) p = ResidueSpec.characterStar ψ p
        · have hw_zero : w p = 0 := by
            unfold w
            rw [ite_eq_right (fun h' => h'.2 he), zero_div]
          rw [hw_zero, he, sub_self]
          simp
        · have hn : ‖((1 : ShiftSpec.Phase) p : ℂ) -
              (ResidueSpec.characterStar ψ p : ℂ)‖ ≤ 2 := by
            simpa only [Circle.norm_coe, one_add_one_eq_two] using
              norm_sub_le (((1 : ShiftSpec.Phase) p : Circle) : ℂ)
                (ResidueSpec.characterStar ψ p : ℂ)
          have hw_prime : w p = 1 / (p : ℝ) := by
            exact congrArg (fun x : ℝ => x / (p : ℝ)) (ite_eq_left ⟨hp', he⟩)
          rw [hw_prime, ← mul_div_assoc, mul_one]
          exact div_le_div_of_nonneg_right (by
            nlinarith [norm_nonneg (((1 : ShiftSpec.Phase) p : ℂ) -
              (ResidueSpec.characterStar ψ p : ℂ))]) (Nat.cast_nonneg p)
      _ ≤ C := by
        unfold C
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hw.sum_le_tsum _
          (fun p _ => hw_nonneg p)) (by norm_num)
  refine (sharpFrequencySeparation ψ (fun j => (j : ℝ)) (fun _ => 0) C
    tendsto_natCast_atTop_atTop (fun _ => by simp only [abs_zero]; positivity) ?_).1
  intro j
  simpa only [Nat.floor_natCast, twist_zero] using hbound j

private theorem square_character_eq_one (χ : ResidueSpec.ModelCharacter)
    (h : HasSummablePrimeExceptions liouvillePhase χ) : χ.character ^ (2 : ℕ) = 1 := by
  classical
  let ψ := primitiveModel (χ.character ^ (2 : ℕ))
  have hψ : HasSummablePrimeExceptions 1 ψ := by
    apply Summable.of_nonneg_of_le _ _ h
    · intro p
      split_ifs <;> positivity
    · intro p
      by_cases he : p.Prime ∧ (1 : ShiftSpec.Phase) p ≠ ResidueSpec.characterStar ψ p
      · have he' : p.Prime ∧ liouvillePhase p ≠ ResidueSpec.characterStar χ p := by
          refine ⟨he.1, fun hagree => he.2 ?_⟩
          have hnd : ¬ p ∣ (χ.level : ℕ) := by
            intro hd
            rw [liouville_at_prime he.1,
              (characterStar_apply_prime χ p he.1).2 (χ.primitive.symm ▸ hd)] at hagree
            exact circle_neg_one_ne_one hagree
          have hχ : χ.character (p : ZMod (χ.level : ℕ)) = -1 := by
            rw [← (completeCharacterPrime χ.character he.1).1 hnd,
              completeModelCharacter, ← hagree, liouville_at_prime he.1, Circle.coe_neg,
              Circle.coe_one]
          symm
          rw [one_eval, ← primitiveExtensionAgreement _ he.1 hnd, ← Circle.coe_eq_one,
            (completeCharacterPrime (χ.character ^ (2 : ℕ)) he.1).1 hnd,
            MulChar.pow_apply' _ two_ne_zero, hχ]
          norm_num
        rw [ite_eq_left he, ite_eq_left he']
      · simpa only [he, ite_false, zero_div] using
          (show 0 ≤ (if p.Prime ∧ liouvillePhase p ≠ ResidueSpec.characterStar χ p
              then (1 : ℝ) else 0) / (p : ℝ) from by split_ifs <;> positivity)
  apply DirichletCharacter.eq_one_iff_conductor_eq_one.mpr
  exact ψ.primitive.symm.trans (conductor_one_of_prime_agreement ψ hψ)

theorem noFirstPower : LiouvilleIndexSpec.noFirstPowerStatement := by
  classical
  intro χ h
  have hnonprincipal : χ.character ≠ 1 := by
    intro hχ
    have hstar : ResidueSpec.characterStar χ = 1 := characterStar_of_conductor_one χ
      (DirichletCharacter.eq_one_iff_conductor_eq_one.mp hχ)
    apply not_summable_one_div_on_primes
    refine h.congr fun p => ?_
    by_cases hp : p.Prime
    · simp [hp, liouville_at_prime hp, hstar, circle_neg_one_ne_one, Set.indicator_of_mem]
    · simp [hp, Set.indicator_of_notMem]
  have hreal (a : ZMod (χ.level : ℕ)) : (χ.character a).im = 0 := by
    rcases MulChar.isQuadratic_iff_sq_eq_one.mpr (square_character_eq_one χ h) a
      with ha | ha | ha <;> simp [ha]
  apply RealCharacter.primeReciprocalDiverges χ.character hreal hnonprincipal
  apply Summable.of_nonneg_of_le _ _ h
  · intro p
    split_ifs <;> positivity
  · intro p
    by_cases hp : p.Prime ∧ χ.character (p : ZMod (χ.level : ℕ)) = 1
    · have hne : liouvillePhase p ≠ ResidueSpec.characterStar χ p := by
        rw [liouville_at_prime hp.1]
        intro he
        have hchar : ResidueSpec.characterStar χ p = 1 := by
          by_cases hd : p ∣ χ.character.conductor
          · exact (characterStar_apply_prime χ p hp.1).2 hd
          · rw [← Circle.coe_eq_one]
            exact ((characterStar_apply_prime χ p hp.1).1 hd).trans hp.2
        exact circle_neg_one_ne_one (he.trans hchar)
      simp [hp, hne]
    · simpa only [hp, ite_false, zero_div] using
        (show 0 ≤ (if p.Prime ∧ liouvillePhase p ≠ ResidueSpec.characterStar χ p
            then (1 : ℝ) else 0) / (p : ℝ) from by split_ifs <;> positivity)

theorem leastPower : LiouvilleIndexSpec.leastPowerStatement := by
  classical
  let χ : ResidueSpec.ModelCharacter := ⟨1, 1, DirichletCharacter.isPrimitive_one_level_one⟩
  have hc : χ.character.conductor = 1 := χ.primitive
  have hs : ResidueSpec.characterStar χ = 1 := characterStar_of_conductor_one χ hc
  have hsq : liouvillePhase ^ (2 : ℕ) = ResidueSpec.characterStar χ := by
    rw [hs]
    apply ext_on_primes
    intro p hp
    rw [npow_eval, liouville_at_prime hp, one_eval, neg_pow_two, one_pow]
  refine ⟨⟨⟨by decide, χ, ?_⟩, ?_⟩, χ, hc, hsq, ?_⟩
  · simp [LiouvilleIndexSpec.HasSummablePrimeExceptions, hsq]
  · rintro e ⟨he, ψ, hψ⟩
    by_contra! hlt
    have he' : e = 1 := by omega
    exact noFirstPower ψ (by simpa [he'] using hψ)
  · simpa only [twist_zero, mul_one] using hsq

end ComplexShiftLimits.LiouvilleIndex

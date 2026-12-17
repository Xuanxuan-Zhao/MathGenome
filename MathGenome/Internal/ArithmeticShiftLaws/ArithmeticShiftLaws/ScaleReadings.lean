import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ScaleReadings
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ShiftLaw

namespace ArithmeticShiftLaws

noncomputable section

abbrev scaleReading := @ScaleReadingsSpec.scaleReading
abbrev signedScaleReading := @ScaleReadingsSpec.signedScaleReading
abbrev scaleReadings := @ScaleReadingsSpec.scaleReadings
abbrev linearScaleReadings := @ScaleReadingsSpec.linearScaleReadings
abbrev scaleEmpiricalLaw := @ScaleReadingsSpec.scaleEmpiricalLaw
abbrev primitiveSlope := ScaleReadingsSpec.primitiveSlope
abbrev primitiveIntercept := ScaleReadingsSpec.primitiveIntercept
abbrev primitiveArgument := ScaleReadingsSpec.primitiveArgument
abbrev primitiveShift := ScaleReadingsSpec.primitiveShift
abbrev primitiveAffineForm := ScaleReadingsSpec.primitiveAffineForm
abbrev primitiveResidue := ScaleReadingsSpec.primitiveResidue
abbrev primitivePosition := ScaleReadingsSpec.primitivePosition
abbrev primitiveReading := @ScaleReadingsSpec.primitiveReading
abbrev primitiveEmpiricalLaw := @ScaleReadingsSpec.primitiveEmpiricalLaw

@[simp]
theorem scaleReading_one {E : Type*} [Zero E] (d : ℕ+) (row : ℕ → E) :
    scaleReading 1 d row = divisibilityLift d row := rfl

theorem scaleReading_eq {E : Type*} [Zero E] (row : ℕ → E) (c d : ℕ+) (n : ℕ) :
    scaleReading c d row n = if (d : ℕ) ∣ n then row ((c : ℕ) * n / (d : ℕ)) else 0 := by
  by_cases hc : (c : ℕ) = 1
  · simp [ScaleReadingsSpec.scaleReading, ShiftLawSpec.divisibilityLift, hc]
  by_cases hd : (d : ℕ) ∣ n
  · simp [ScaleReadingsSpec.scaleReading, ShiftLawSpec.divisibilityLift, hc, hd,
      Nat.mul_div_assoc _ hd]
  · simp [ScaleReadingsSpec.scaleReading, ShiftLawSpec.divisibilityLift, hd]

theorem primitiveReduced (s : ℚ) :
    (primitiveIntercept s).natAbs.Coprime (primitiveSlope s : ℕ) ∧
      (primitiveIntercept s : ℚ) / ((primitiveSlope s : ℕ) : ℚ) = s :=
  ⟨s.reduced, s.num_div_den⟩

private theorem primitiveOffset (s : ℚ) :
    ((primitiveAffineForm s).2.val : ℤ) = s.num % (s.den : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr s.den_ne_zero))

theorem primitiveArgument_eq_affineArgument (s : ℚ) (n : ℤ) :
    primitiveArgument s n = affineArgument (primitiveAffineForm s) (n + primitiveShift s) := by
  change (s.den : ℤ) * n + s.num =
    (s.den : ℤ) * (n + s.num / (s.den : ℤ)) + ((primitiveAffineForm s).2.val : ℤ)
  rw [primitiveOffset, mul_add, add_assoc,
    add_comm ((s.den : ℤ) * (s.num / (s.den : ℤ))), Int.emod_add_mul_ediv]

theorem primitiveRationalPosition (s : ℚ) :
    rationalPosition (primitiveShift s) (primitiveAffineForm s) = s := by
  change (↑(s.num / (s.den : ℤ)) : ℚ) + ((primitiveAffineForm s).2.val : ℚ) / (s.den : ℚ) = s
  refine Eq.trans ?_ s.num_div_den
  have hd : (s.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr s.den_ne_zero
  apply (eq_div_iff hd).2
  rw [add_mul, div_mul_cancel₀ _ hd]
  exact_mod_cast (show s.num / (s.den : ℤ) * (s.den : ℤ) +
    ((primitiveAffineForm s).2.val : ℤ) = s.num by
    rw [primitiveOffset, add_comm, Int.emod_add_ediv_mul])

end

end ArithmeticShiftLaws

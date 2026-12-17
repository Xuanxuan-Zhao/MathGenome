import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.JointTests
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PowerCorrection

open scoped BigOperators

namespace ComplexShiftLimits

noncomputable section

abbrev FullModulusWords := @JointTestSpec.FullModulusWords
abbrev ModulusWordTendsToZero := JointTestSpec.ModulusWordTendsToZero
abbrev retainedCoordinates := @JointTestSpec.retainedCoordinates
abbrev retainedTuple := @JointTestSpec.retainedTuple
abbrev maskedCharacter := @JointTestSpec.maskedCharacter
abbrev phaseCharacter := @JointTestSpec.phaseCharacter
abbrev StronglyAperiodicPhase := JointTestSpec.StronglyAperiodicPhase
abbrev HasExactCharacterCentre := JointTestSpec.HasExactCharacterCentre
abbrev FullJointWords := @JointTestSpec.FullJointWords
abbrev FullMaskedCharacterWords := @JointTestSpec.FullMaskedCharacterWords
abbrev JointPrimeCharacterTests := @JointTestSpec.JointPrimeCharacterTests

@[simp]
theorem mem_retainedCoordinates {s : ℕ} (f : Fin s → Positive → ℂ) (j : Fin s) :
    j ∈ retainedCoordinates f ↔ ¬ ModulusWordTendsToZero (f j) := by
  classical
  simp [retainedCoordinates, JointTestSpec.retainedCoordinates]

theorem maskedCharacter_of_common_live {ι : Type*} [Fintype ι]
    (f : ι → Positive → ℂ) (v : ι → ℤ) (n : Positive) (h : ∀ j, f j n ≠ 0) :
    maskedCharacter f v n = ∏ j, (f j n / (‖f j n‖ : ℂ)) ^ v j := by
  classical
  unfold maskedCharacter JointTestSpec.maskedCharacter
  rw [ite_eq_left h]
  change Circle.coeHom (∏ j, canonicalPrimePhase (f j) n ^ v j) = _
  rw [map_prod]
  change (∏ j, ((canonicalPrimePhase (f j) n ^ v j : Circle) : ℂ)) = _
  apply Finset.prod_congr rfl
  intro j _
  rw [Circle.coe_zpow]
  simp [canonicalPrimePhase, PowerCorrectionSpec.canonicalPrimePhase, h j]

@[simp]
theorem maskedCharacter_eq_zero_iff {ι : Type*} [Fintype ι]
    (f : ι → Positive → ℂ) (v : ι → ℤ) (n : Positive) :
    maskedCharacter f v n = 0 ↔ ∃ j, f j n = 0 := by
  classical
  by_cases h : ∀ j, f j n ≠ 0
  · simp [maskedCharacter, JointTestSpec.maskedCharacter, h]
  · simpa [maskedCharacter, JointTestSpec.maskedCharacter, h] using (not_forall.mp h)

@[simp]
theorem phaseCharacter_apply {ι : Type*} [Fintype ι] (g : ι → Phase) (v : ι → ℤ)
    (n : ℕ) : phaseCharacter g v n = ∏ j, g j n ^ v j := by
  let eval : Phase →* Circle :=
    { toFun := fun F => F n, map_one' := rfl, map_mul' := fun _ _ => rfl }
  change eval (∏ j, g j ^ v j) = _
  simp [map_prod, map_zpow, eval]

end
end ComplexShiftLimits

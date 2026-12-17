import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.CharacterNecessity
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ExactCharacterTest
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.NonexactCharacterTest
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.SupportCharacters

import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ExactCharacterTest
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.NonexactCharacterTest
open Filter
open scoped Topology

namespace ComplexShiftLimits.CharacterNecessity

open ShiftSpec (Positive Phase twist IsMultiplicative)
open ResidueSpec (centreRotation)
open ApproximationSpec (exactPowers IsExactPretence)
open CommonCorrectionSpec (RetainedModulusWords)
open CharacterNecessitySpec

theorem fullCharacters_conditional : fullCharactersStatement :=
  SupportCharacters.fullCharacters

private theorem twist_zero : twist 0 = 1 := by
  apply Subtype.ext
  funext n
  change Circle.exp (0 * Real.log (n : ℝ)) = 1
  simp

theorem primeTests_conditional
    (exactTest : ExactCharacterTestSpec.necessityStatement)
    (nonexactTest : NonexactCharacterTestSpec.nonexactCharacterTestStatement) :
    primeTestsStatement := by
  classical
  intro s f hmul hmod hwords
  have hretained : RetainedModulusWords (retainedTuple f) := by
    intro i
    exact ⟨hmod i.val, (mem_retainedCoordinates f i.val).mp i.property⟩
  have hmulRetained : ∀ i, IsMultiplicative (retainedTuple f i) := fun i => hmul i.val
  intro v
  let F : Phase := phaseCharacter (fun i => PowerCorrectionSpec.canonicalPhase (retainedTuple f i)) v
  change HasExactCharacterCentre F ∨ StronglyAperiodicPhase F
  by_cases h : (1 : ℤ) ∈ exactPowers F
  · obtain ⟨χ, w, t, hpretPow⟩ := h
    have hpret : IsExactPretence F χ w t := by simpa only [zpow_one] using hpretPow
    obtain ⟨μ, hμ⟩ := hwords v
    obtain ⟨rfl, η, hη⟩ := exactTest (retainedTuple f) hmulRetained hretained v μ χ w t hμ hpret
    apply Or.inl
    refine ⟨χ, w, η, ?_, hpret.1, ?_⟩
    · simpa only [twist_zero, mul_one] using hpret.2
    · exact hη.comp tendsto_PNat_val_atTop_atTop
  · exact Or.inr (nonexactTest (retainedTuple f) hmulRetained hretained v (hwords v) h)

end ComplexShiftLimits.CharacterNecessity

theorem _root_.«ComplexShiftLimits».«CharacterNecessity».«fullCharacters» : _root_.«ComplexShiftLimits».«CharacterNecessitySpec».«fullCharactersStatement» :=
  @_root_.«ComplexShiftLimits».«CharacterNecessity».«fullCharacters_conditional»
theorem _root_.«ComplexShiftLimits».«CharacterNecessity».«primeTests» : _root_.«ComplexShiftLimits».«CharacterNecessitySpec».«primeTestsStatement» :=
  @_root_.«ComplexShiftLimits».«CharacterNecessity».«primeTests_conditional» (@_root_.«ComplexShiftLimits».«ExactCharacterTest».«necessity») (@_root_.«ComplexShiftLimits».«nonexactCharacterTest»)

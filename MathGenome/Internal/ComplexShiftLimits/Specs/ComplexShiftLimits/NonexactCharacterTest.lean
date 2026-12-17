import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.CommonCorrection
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.StrongExclusion

namespace ComplexShiftLimits.NonexactCharacterTestSpec

open ShiftSpec JointTestSpec CommonCorrectionSpec ApproximationSpec

/-- The strong character test for a fully convergent scalar masked word
whose completed phase character has no exact representation at order one. -/
def nonexactCharacterTestStatement : Prop :=
  ∀ {ι : Type} [Fintype ι] (f : ι → Positive → ℂ),
    (∀ i, IsMultiplicative (f i)) → RetainedModulusWords f →
    ∀ v : ι → ℤ,
      let F := phaseCharacter (fun i => PowerCorrectionSpec.canonicalPhase (f i)) v
      (∃ μ, IsFullShiftLimit (extend (maskedCharacter f v)) μ) →
      (1 : ℤ) ∉ exactPowers F →
      StronglyAperiodicPhase F

end ComplexShiftLimits.NonexactCharacterTestSpec

import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.CommonCorrection
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ExactLimits

open Filter
open scoped Topology

namespace ComplexShiftLimits.ExactCharacterTestSpec

open ShiftSpec CommonCorrectionSpec JointTestSpec PowerCorrectionSpec
  ApproximationSpec ResidueSpec

/-- In the exact branch, full convergence of the character on the common live set
forces zero Archimedean frequency and convergence of the residual centre. -/
def necessityStatement : Prop :=
  ∀ {ι : Type} [Fintype ι] (f : ι → Positive → ℂ),
    (∀ i, IsMultiplicative (f i)) → RetainedModulusWords f →
    ∀ (v : ι → ℤ) (μ : ProcessLaw ℂ) (χ : ModelCharacter) (w : Phase) (t : ℝ),
      IsFullShiftLimit (extend (maskedCharacter f v)) μ →
      IsExactPretence (phaseCharacter (fun i => canonicalPhase (f i)) v) χ w t →
      t = 0 ∧ ∃ η : Circle, Tendsto (centreRotation w) atTop (𝓝 η)

end ComplexShiftLimits.ExactCharacterTestSpec

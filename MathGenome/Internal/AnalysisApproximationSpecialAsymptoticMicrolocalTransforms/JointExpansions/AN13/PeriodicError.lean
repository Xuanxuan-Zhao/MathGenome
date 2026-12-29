import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.PeriodicError
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.Periodic
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.IntervalPoly

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace JointExpansions.AN13.Periodic

-- Keep the canonical definitions transparent for use in subsequent estimates.
abbrev XLp := @Specs.JointExpansions.AN13.Periodic.XLp
abbrev XSup := @Specs.JointExpansions.AN13.Periodic.XSup
abbrev realTrigDegreeLp := @Specs.JointExpansions.AN13.Periodic.realTrigDegreeLp
abbrev realErrorLp := @Specs.JointExpansions.AN13.Periodic.realErrorLp
abbrev complexTrigDegreeLp := @Specs.JointExpansions.AN13.Periodic.complexTrigDegreeLp
abbrev complexErrorLp := @Specs.JointExpansions.AN13.Periodic.complexErrorLp
abbrev translateLp := @Specs.JointExpansions.AN13.Periodic.translateLp
abbrev differenceLp := @Specs.JointExpansions.AN13.Periodic.differenceLp
abbrev modulusLp := @Specs.JointExpansions.AN13.Periodic.modulusLp
abbrev algebraicErrorLp := @Specs.JointExpansions.AN13.Periodic.algebraicErrorLp
abbrev realErrorSup := @Specs.JointExpansions.AN13.Periodic.realErrorSup
abbrev complexErrorSup := @Specs.JointExpansions.AN13.Periodic.complexErrorSup
abbrev translateSup := @Specs.JointExpansions.AN13.Periodic.translateSup
abbrev differenceSup := @Specs.JointExpansions.AN13.Periodic.differenceSup
abbrev modulusSup := @Specs.JointExpansions.AN13.Periodic.modulusSup
abbrev algebraicErrorSup := @Specs.JointExpansions.AN13.Periodic.algebraicErrorSup

variable {𝕂 : Type} [RCLike 𝕂]

@[simp] theorem translateSup_apply (h : ℝ) (f : XSup 𝕂) (x : Circle) :
    translateSup h f x = f (x + (h : Circle)) := rfl

theorem translateLp_ae (p : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (p < ∞)]
    (h : ℝ) (f : XLp 𝕂 p) :
    translateLp p h f =ᵐ[haar] fun x => f (x + (h : Circle)) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right haar (h : Circle))

end JointExpansions.AN13.Periodic

import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.FreeInverse
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.RestrictedKernel

open MeasureTheory
namespace JointExpansions.AN19.Expected

/-- The global inverse is on the initial sheet. The entire family on any
bounded measurable set agrees there with the inverse on zero-extended data. -/
def outgoingFreeGreen : Prop :=
  FreeInverse.Expected.freeInverse ∧
  restrictedKernel ∧
  ∀ (B : Set (E 3)), MeasurableSet B →
    ∀ (k : ℂ) (R : spaceL2 →L[ℂ] spaceL2) (K : restrictedL2 B →L[ℂ] restrictedL2 B),
      isFreeInverse k R → isRestrictedGreen B k K →
      ∀ f : restrictedL2 B, ∃ F : spaceL2,
        ⇑F =ᵐ[volume] B.indicator (⇑f) ∧
        ⇑(K f) =ᵐ[volume.restrict B] ⇑(R F)

end JointExpansions.AN19.Expected

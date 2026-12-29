import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.GreenData

noncomputable section
open MeasureTheory
open scoped ContDiff
namespace JointExpansions.AN19.FreeInverse.Expected

def fundamentalSolution : Prop :=
  ∀ (k : ℂ) (φ : E 3 → ℂ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
    testPairing (greenKernel k) (fun x =>
      (∑ j : Fin 3, D j (D j φ) x) - k ^ 2 * φ x) = φ 0

def freeInverse : Prop :=
  ∀ k : ℂ, 0 < k.im → ∃ R : spaceL2 →L[ℂ] spaceL2,
    isFreeInverse k R ∧ hasGreenKernel k R

end JointExpansions.AN19.FreeInverse.Expected

import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.C01_SCALE
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

open Set Real
open scoped ContDiff
namespace JointExpansions.AN15.ObstructionSpec
open ScaleSpec

def differentiationObstruction : Prop :=
  let F := fun h : ℝ => exp (-1 / h) * sin (exp (2 / h))
  ContDiffOn ℝ ∞ F (Ioi 0) ∧
  HasExpansion (fun h (_ : Unit) => F h) (fun _ _ => (0 : ℝ)) (fun j h => h ^ j) ∧
  ∀ δ : ℝ, 0 < δ → ∀ M : ℝ, ∃ h ∈ Ioo 0 δ, M < |deriv F h|

end JointExpansions.AN15.ObstructionSpec

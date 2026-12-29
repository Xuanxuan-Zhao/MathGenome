import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.RadonData
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

open JointExpansions.AN19
namespace JointExpansions.AN16.D02_02.Expected

def radialSupport : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ (f : SchwartzMap (E n) ℂ) (h : ℝ → ℂ),
    (∀ x, f x = h (‖x‖ ^ 2)) → ∀ A : ℝ, 0 ≤ A →
    (∀ (ω : Direction n) (s : ℝ), A < |s| → R f ω s = 0) →
    ∀ x : E n, A < ‖x‖ → f x = 0

end JointExpansions.AN16.D02_02.Expected

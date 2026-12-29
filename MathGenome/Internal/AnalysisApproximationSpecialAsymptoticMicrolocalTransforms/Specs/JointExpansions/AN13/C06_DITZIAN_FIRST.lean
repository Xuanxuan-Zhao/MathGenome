import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.WeightedModulus
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.C06_COSINE_TRANSPORT

namespace JointExpansions.AN13.Expected
open Specs.JointExpansions.AN13.Periodic Real

def firstComparison : Prop :=
  ∀ {𝕂 : Type} [RCLike 𝕂] (f : C(SymmInterval, 𝕂)) (t : ℝ), 0 < t →
    let ω := modulusSup 1 (cosineLift 𝕂 f)
    ω t ≤ firstWeightedModulus f t ∧
    firstWeightedModulus f t ≤ ω (π / √2 * t) ∧
    firstWeightedModulus f t ≤ (1 + π / √2) * ω t

def firstEstimates : Prop :=
  ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
    (∀ f : C(SymmInterval, ℝ), angularBounds 1 A B
      (fun k => algebraicErrorSup k f) (firstWeightedModulus f)) ∧
    (∀ f : C(SymmInterval, ℂ), angularBounds 1 A B
      (fun k => algebraicErrorSup k f) (firstWeightedModulus f))

end JointExpansions.AN13.Expected

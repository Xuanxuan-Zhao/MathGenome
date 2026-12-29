import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.GaussNonresonant
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C01_EULER_PRODUCT

open Complex
namespace JointExpansions.AN14.Specs

def gaussConnectAtOne : Prop :=
  gaussConnection ∧ gaussConnection_removable ∧
  ∀ a b : ℂ, allowed a → allowed b → allowed (a+b) →
    ∀ w : ℂ, ‖w‖ < 1 → w ∈ slitPlane →
      HasSum (fun n : ℕ =>
        Gamma (a+b) / (Gamma a * Gamma b) *
          (rising a n * rising b n / (n.factorial : ℂ)^2 * w^n) *
          (2 * digamma (n+1) - digamma (a+n) - digamma (b+n) - log w))
        (gaussF a b (a+b) (1-w))

end JointExpansions.AN14.Specs

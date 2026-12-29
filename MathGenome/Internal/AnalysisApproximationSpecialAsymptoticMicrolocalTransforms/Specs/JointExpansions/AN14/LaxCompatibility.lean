import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.LaxMatrices
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.LinearContinuation

open Set Filter Topology
namespace Specs.JointExpansions.AN14

/-- Local simultaneous solutions with arbitrary initial state (ψ, ψ_x).
The coordinates in the product are (t,x). -/
def laxCompatibleI (q p : ℂ → ℂ) (D : Set (ℂ × ℂ)) : Prop :=
  ∀ z ∈ D, ∀ v : Fin 2 → ℂ, ∃ W : ℂ × ℂ → Fin 2 → ℂ, W z = v ∧
    ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ W w ∧
      HasDerivAt (fun x => W (w.1,x)) ((laxAI q p w.2 w.1).mulVec (W w)) w.2 ∧
      HasDerivAt (fun t => W (t,w.2)) ((laxBI q p w.2 w.1).mulVec (W w)) w.1

def laxCompatibilityIType : Prop :=
  ∀ {q p : ℂ → ℂ} {D : Set (ℂ × ℂ)}, IsOpen D →
    (∀ z ∈ D, DifferentiableAt ℂ q z.1 ∧ DifferentiableAt ℂ p z.1 ∧
      laxRI q z.2 z.1 ≠ 0) →
    (laxCompatibleI q p D ↔ ∀ z ∈ D, laxCurvatureI q p z.2 z.1 = 0)

end Specs.JointExpansions.AN14

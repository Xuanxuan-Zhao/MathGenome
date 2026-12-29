import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.FormalParameters

namespace JointExpansions.AN19.PresentationSpec
open AlgebraicSpec ParameterSpec

def smoothPresentation : Prop :=
  ∀ {n : ℕ} (p : affinePoint n), smoothAt p →
    ∃ (m k : ℕ) (e : Fin n ≃ Fin m ⊕ Fin k) (g : Fin k → affinePolynomials n),
      localEquations p = (Ideal.span (Set.range g)).map (algebraMap _ (ambientLocal p.1)) ∧
      system p e g 0 = 0 ∧
      Function.Bijective (fderiv ℂ (fun w => system p e g (0,w)) 0)

end JointExpansions.AN19.PresentationSpec

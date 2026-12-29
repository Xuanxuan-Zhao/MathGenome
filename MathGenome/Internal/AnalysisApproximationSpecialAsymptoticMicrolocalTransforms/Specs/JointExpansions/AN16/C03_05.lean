import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.FractionalSemigroup
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.ComplexPrimitive

open MeasureTheory
namespace JointExpansions.AN16.Expected

def fractionalVolterra : Prop :=
  fractionalIntegralLaw ∧ fractionalSemigroup

def abelInversion : Prop :=
  ∀ c a : ℝ, 0 < c → 0 < a → a < 1 → ∀ g, LaplaceMem c 1 g →
    let solution := fun f => LaplaceMem c 1 f ∧ fractionalIntegral a f =ᵐ[halfLine] g
    let primitive := fun G : ℝ → ℂ =>
      fractionalIntegral (1-a) g =ᵐ[halfLine] G ∧
      (∀ T : ℝ, 0 ≤ T → AbsolutelyContinuousOnInterval G 0 T) ∧
      G 0 = 0 ∧ LaplaceMem c 1 (deriv G)
    ((∃ f, solution f) ↔ ∃ G, primitive G) ∧
    (∀ G, primitive G → solution (deriv G) ∧ ∀ f, solution f → f =ᵐ[halfLine] deriv G) ∧
    ∀ f h, solution f → solution h → f =ᵐ[halfLine] h

end JointExpansions.AN16.Expected

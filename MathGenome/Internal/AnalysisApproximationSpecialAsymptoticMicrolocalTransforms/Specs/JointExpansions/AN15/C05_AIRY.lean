import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.AiryIntegral

open scoped ComplexConjugate
namespace JointExpansions.AN15.Airy.Expected

def canonicalAi : Prop :=
  Differentiable ℂ Ai ∧ ∀ z : ℂ, deriv (deriv Ai) z = z * Ai z

def canonicalBi : Prop :=
  Differentiable ℂ Bi ∧ ∀ z : ℂ, deriv (deriv Bi) z = z * Bi z

def Ai_rotation : Prop :=
  ∀ z : ℂ, Ai z + omega * Ai (omega * z) + omega ^ 2 * Ai (omega ^ 2 * z) = 0

def Ai_conj : Prop := ∀ z : ℂ, Ai (conj z) = conj (Ai z)
def Bi_conj : Prop := ∀ z : ℂ, Bi (conj z) = conj (Bi z)

def Ai_real_derivs : Prop :=
  ∀ (n : ℕ) (x : ℝ), (↑(iteratedDeriv n AiReal x) : ℂ) = iteratedDeriv n Ai x ∧
    HasDerivAt (iteratedDeriv n AiReal) (iteratedDeriv (n+1) AiReal x) x

def Bi_real_derivs : Prop :=
  ∀ (n : ℕ) (x : ℝ), (↑(iteratedDeriv n BiReal x) : ℂ) = iteratedDeriv n Bi x ∧
    HasDerivAt (iteratedDeriv n BiReal) (iteratedDeriv (n+1) BiReal x) x

end JointExpansions.AN15.Airy.Expected

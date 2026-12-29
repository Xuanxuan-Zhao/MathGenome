import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.AiryData
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

noncomputable section
open MeasureTheory Complex Set
namespace JointExpansions.AN15.Airy

def rayMoment (u : ℂ) (k : ℕ) (z : ℂ) (r : ℝ) : ℂ :=
  u * (-(r * u)) ^ k * kernel (r * u) z

def contourMoment (k : ℕ) (z : ℂ) : ℂ :=
  (∫ r : ℝ in Ioi 0, rayMoment uPlus k z r - rayMoment uMinus k z r) /
    (2 * Real.pi * I)

namespace Expected

def rayMoment_integrable : Prop :=
  ∀ (u : ℂ), u = uPlus ∨ u = uMinus → ∀ (k : ℕ) (z : ℂ),
    IntegrableOn (rayMoment u k z) (Ioi 0)

def differentiable_Ai : Prop := Differentiable ℂ Ai

def iteratedDeriv_Ai : Prop :=
  ∀ (k : ℕ) (z : ℂ), iteratedDeriv k Ai z = contourMoment k z

def Ai_ode : Prop := ∀ z : ℂ, deriv (deriv Ai) z = z * Ai z

end Expected
end JointExpansions.AN15.Airy

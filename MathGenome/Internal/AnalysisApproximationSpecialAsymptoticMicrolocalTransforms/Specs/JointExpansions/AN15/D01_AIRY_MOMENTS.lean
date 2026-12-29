import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.BendRays
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.CubicData
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
open Filter Complex
open scoped Topology
namespace JointExpansions.AN15.Airy

/-- Each half-line has its own improper limit. -/
def HasTwoTailIntegral (f : ℝ → ℂ) (v : ℂ) : Prop :=
  ∃ L U : ℂ, Tendsto (fun R : ℝ => ∫ t in -R..0, f t) atTop (𝓝 L) ∧
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, f t) atTop (𝓝 U) ∧
    L + U = v

def Expected.realCubicMoments : Prop :=
  ∀ ζ l : ℝ, 0 < l →
    HasTwoTailIntegral
      (fun t => exp (I * l * Specs.JointExpansions.AN15.realCubicPhase ζ t))
      (2 * Real.pi * (l ^ (-(1/3 : ℝ)) : ℝ) * Ai (-(l ^ (2/3 : ℝ) * ζ : ℝ))) ∧
    HasTwoTailIntegral
      (fun t => t * exp (I * l * Specs.JointExpansions.AN15.realCubicPhase ζ t))
      (-2 * Real.pi * I * (l ^ (-(2/3 : ℝ)) : ℝ) * deriv Ai (-(l ^ (2/3 : ℝ) * ζ : ℝ)))

end JointExpansions.AN15.Airy

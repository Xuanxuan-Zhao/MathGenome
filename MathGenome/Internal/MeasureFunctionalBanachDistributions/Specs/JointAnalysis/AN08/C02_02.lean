import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.DualFormula
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.P1.UniformSmoothDuality

namespace JointAnalysis.AN08.Moduli.Spec
open ExpandedFA.P1
universe u v

def moduliDuality : Prop :=
  dualFormula.{u,v} ∧
  UniformSmoothDuality.Spec.ConvexIffDualSmooth.{u,v} ∧
  UniformSmoothDuality.Spec.SmoothIffDualConvex.{u,v}

/-- The same scalar-linear supports give the pointwise derivatives and
the uniform approximation, with arbitrary increments in the ambient space. -/
def sphereNormDerivative : Prop :=
  ∀ (𝕜 : Type u) (E : Type v) [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E], UniformlySmoothValue 𝕜 E →
    letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
    ∃ f : UniformFrechetNorm.Spec.UnitSphere E → (E →L[𝕜] 𝕜),
      (∀ x, ‖f x‖ = 1 ∧ f x x = 1 ∧
        ∀ g : E →L[𝕜] 𝕜, ‖g‖ = 1 → g x = 1 → g = f x) ∧
      (∀ (x : UniformFrechetNorm.Spec.UnitSphere E) (h : E), 0 ≤ ‖(x : E) + h‖ - 1 - RCLike.re (f x h) ∧
        ‖(x : E) + h‖ - 1 - RCLike.re (f x h) ≤ 2 * rhoValue 𝕜 E ‖h‖) ∧
      (∀ x, HasFDerivAt (fun y : E => ‖y‖)
        (RCLike.reCLM.comp ((f x).restrictScalars ℝ)) (x : E)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ (x : UniformFrechetNorm.Spec.UnitSphere E) (h : E), ‖h‖ < δ →
          |‖(x : E) + h‖ - 1 - RCLike.re (f x h)| ≤ ε * ‖h‖)

end JointAnalysis.AN08.Moduli.Spec

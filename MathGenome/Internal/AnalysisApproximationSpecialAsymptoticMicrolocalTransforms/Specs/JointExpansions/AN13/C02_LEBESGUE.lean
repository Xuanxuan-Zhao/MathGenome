import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.Cardinals
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.ProjectionBound
import Mathlib.Topology.ContinuousMap.Compact

noncomputable section
namespace JointExpansions.AN13

def interpolationCLM (𝕂 : Type*) [RCLike 𝕂] {a b : ℝ} {n : ℕ}
    (x : Fin (n+1) → Set.Icc a b) : C(Set.Icc a b, 𝕂) →L[𝕂] C(Set.Icc a b, 𝕂) :=
  ∑ j, (ContinuousMap.evalCLM 𝕂 (M := 𝕂) (x j)).smulRight (cardinalFun 𝕂 x j)

namespace Expected

universe u v

def lebesgueProjection : Prop := Specs.JointExpansions.AN13.projectionBound.{u,v}

def lebesgueInterpolation : Prop :=
  ∀ (𝕂 : Type*) [RCLike 𝕂] {a b : ℝ} {n : ℕ} (x : Fin (n+1) → Set.Icc a b),
    Function.Injective x →
    (∀ f, interpolationCLM 𝕂 x f = intervalInterpolant 𝕂 x f) ∧
    LinearMap.IsProj (intervalPoly 𝕂 a b n) (interpolationCLM 𝕂 x) ∧
    IsGreatest (Set.range fun t => ∑ j, ‖cardinalFun 𝕂 x j t‖) ‖interpolationCLM 𝕂 x‖ ∧
    ∀ f, ‖f - intervalInterpolant 𝕂 x f‖ ≤
      (1 + ‖interpolationCLM 𝕂 x‖) * Metric.infDist f (intervalPoly 𝕂 a b n : Set _)

end Expected
end JointExpansions.AN13

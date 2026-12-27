import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.TorusDecay
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.VectorTests

open ExpandedFA.PartIV.Periodic JointAnalysis.AN07.TorusProductSpec

namespace JointAnalysis.AN11.VectorTorusSpec

/-- The uniformity is the additive uniformity. The inner continuous linear map
space carries Mathlib's topology of uniform convergence on bounded sets. -/
def correspondence : Prop :=
  ∀ {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
    [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℂ E]
    [T2Space E] [LocallyConvexSpace ℝ E] [CompleteSpace E]
    (a b : ℕ) (B : Smooth ℂ a →ₗ[ℂ] Smooth ℂ b →ₗ[ℂ] E),
    let separate := (∀ g, Continuous (fun f => B f g)) ∧ (∀ f, Continuous (B f))
    (separate ↔ ∃! K : Smooth ℂ (a+b) →L[ℂ] E, ∀ f g, K (tensor f g) = B f g) ∧
    (separate ↔ ∃! A : Smooth ℂ a →L[ℂ] Smooth ℂ b →L[ℂ] E, ∀ f g, A f g = B f g)

end JointAnalysis.AN11.VectorTorusSpec

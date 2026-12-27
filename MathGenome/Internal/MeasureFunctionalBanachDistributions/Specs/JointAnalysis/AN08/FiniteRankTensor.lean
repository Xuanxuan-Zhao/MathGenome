import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.Approximable
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C06_01
import Mathlib.Analysis.Normed.Operator.Bilinear

noncomputable section
open scoped TensorProduct
namespace JointAnalysis.AN08.FiniteRankTensorSpec

def mapType := ∀ (𝕜 X Y : Type*) [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 X] [NormedSpace 𝕜 Y],
    (X →L[𝕜] 𝕜) ⊗[𝕜] Y →ₗ[𝕜] (X →L[𝕜] Y)

def mapValue : mapType := fun 𝕜 X Y _ _ _ _ _ =>
  TensorProduct.lift (ContinuousLinearMap.smulRightL 𝕜 X Y).toLinearMap₁₂

def identification : Prop :=
  ∀ (𝕜 X Y : Type*) [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 X] [NormedSpace 𝕜 Y],
    let J := mapValue 𝕜 X Y
    (∀ (n : ℕ) (f : Fin n → X →L[𝕜] 𝕜) (y : Fin n → Y) (x : X),
      J (∑ i, f i ⊗ₜ[𝕜] y i) x = ∑ i, f i x • y i) ∧
    LinearMap.range J = Specs.finiteRank 𝕜 X Y ∧
    (∀ u, ‖J u‖ = C06_01Spec.epsValue u) ∧ Function.Injective J

end JointAnalysis.AN08.FiniteRankTensorSpec

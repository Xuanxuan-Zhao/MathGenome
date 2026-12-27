import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.TensorTopology
import Mathlib.Analysis.InnerProductSpace.Orthonormal

open scoped TensorProduct
open Filter
namespace JointAnalysis.AN07.D03_09Spec
open TensorTopologySpec D03_01Spec

/-- Index zero denotes the first vector of the sequence. -/
noncomputable def diagonal (𝕜 : Type*) {H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (e : ℕ → H) (n : ℕ) : H ⊗[𝕜] H :=
  ∑ i : Fin n, e i ⊗ₜ[𝕜] e i

/-- An infinite orthonormal sequence already implies infinite dimension. -/
def TwoNorms : Prop :=
  ∀ (𝕜 H : Type*) [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] (e : ℕ → H), Orthonormal 𝕜 e →
    let p := normSeminorm 𝕜 H
    let u := diagonal 𝕜 e
    (∀ n : ℕ, 0 < n → injectiveValue p p (u n) = 1 ∧ projectiveValue p p (u n) = n) ∧
    Tendsto (fun n => projectiveValue p p (u n) / injectiveValue p p (u n)) atTop atTop ∧
    ¬ Continuous (Y := Space true 𝕜 H H) (fun x : Space false 𝕜 H H => x)

end JointAnalysis.AN07.D03_09Spec

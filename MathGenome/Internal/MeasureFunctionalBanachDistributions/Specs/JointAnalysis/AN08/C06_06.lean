import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C06_05

namespace JointAnalysis.AN08.Specs
open Filter Topology
universe u v w

def error_on_net : Prop :=
  ∀ (𝕜 : Type u) (X : Type v) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (F : X →L[𝕜] X) (K D : Set X) (L a δ : ℝ), ‖F‖ ≤ L →
    (∀ x ∈ K, ∃ z ∈ D, ‖x - z‖ ≤ δ) → (∀ z ∈ D, ‖F z - z‖ ≤ a) →
    ∀ x ∈ K, ‖F x - x‖ ≤ a + (1 + L) * δ

def hasLambdaBAP_iff_finite : Prop :=
  ∀ (𝕜 : Type u) (X : Type v) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (L : ℝ), 1 ≤ L → (HasLambdaBAP 𝕜 X L ↔
    ∀ S : Set X, S.Finite → ∀ η : ℝ, 0 < η →
      ∃ F ∈ finiteRank 𝕜 X X, ‖F‖ ≤ L ∧ ∀ x ∈ S, ‖F x - x‖ < η)

def hasLambdaBAP_iff_net : Prop :=
  ∀ (𝕜 : Type u) (X : Type v) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (L : ℝ), 1 ≤ L → (HasLambdaBAP 𝕜 X L ↔
    ∃ (ι : Type v) (_ : Preorder ι) (_ : Nonempty ι) (_ : IsDirectedOrder ι)
      (F : ι → X →L[𝕜] X), (∀ i, F i ∈ finiteRank 𝕜 X X ∧ ‖F i‖ ≤ L) ∧
      ∀ x, Tendsto (fun i => F i x) atTop (𝓝 x))

def hasLambdaBAP_of_net : Prop :=
  ∀ (𝕜 : Type u) (X : Type v) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (L : ℝ), 1 ≤ L → ∀ (ι : Type w) [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
      (F : ι → X →L[𝕜] X), (∀ i, F i ∈ finiteRank 𝕜 X X ∧ ‖F i‖ ≤ L) →
      (∀ x, Tendsto (fun i => F i x) atTop (𝓝 x)) → HasLambdaBAP 𝕜 X L

end JointAnalysis.AN08.Specs

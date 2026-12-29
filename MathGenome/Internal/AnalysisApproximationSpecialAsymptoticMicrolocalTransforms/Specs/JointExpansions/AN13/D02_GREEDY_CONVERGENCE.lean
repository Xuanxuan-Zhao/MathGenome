import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.Greedy

namespace Specs.JointExpansions.AN13
open Filter Topology
universe u v

def greedy_convergence : Prop :=
  ∀ (𝕂 : Type u) [RCLike 𝕂] {X : Type v} [NormedAddCommGroup X]
    [NormedSpace 𝕂 X] [CompleteSpace X] (F : Set X) (γ : ℝ),
    F.Nonempty → IsCompact F → 0 < γ → γ ≤ 1 →
    kolmogorovWidth 𝕂 F 0 = (⨆ f : F, ‖(f : X)‖) ∧
    (∃ (V : ℕ → Submodule 𝕂 X) (f : ℕ → X), IsWeakGreedy F γ V f) ∧
    Antitone (kolmogorovWidth 𝕂 F) ∧
    Tendsto (kolmogorovWidth 𝕂 F) atTop (𝓝 0) ∧
    ∀ (V : ℕ → Submodule 𝕂 X) (f : ℕ → X), IsWeakGreedy F γ V f →
      (∀ j, FiniteDimensional 𝕂 (V j) ∧ Module.finrank 𝕂 (V j) ≤ j) ∧
      (∀ i j, i ≤ j → subspaceError F (V i) = 0 →
        V j = V i ∧ subspaceError F (V j) = 0) ∧
      (∀ j, kolmogorovWidth 𝕂 F j ≤ subspaceError F (V j)) ∧
      Antitone (fun j => subspaceError F (V j)) ∧
      Tendsto (fun j => subspaceError F (V j)) atTop (𝓝 0)

end Specs.JointExpansions.AN13

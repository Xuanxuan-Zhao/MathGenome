import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.Greedy
import Mathlib.Analysis.Normed.Group.Constructions

namespace Specs.JointExpansions.AN13

universe u

def banach_gap : Prop :=
  ∀ (𝕂 : Type u) [RCLike 𝕂] (k : ℕ),
    let m : ℕ := 2 ^ k
    let F := Set.range (fun i : Fin (2*m) => Pi.single i (1 : 𝕂))
    (1 / (8 * Real.sqrt m) ≤ kolmogorovWidth 𝕂 F m ∧
      kolmogorovWidth 𝕂 F m ≤ 1 / Real.sqrt m) ∧
    ∀ (γ : ℝ) (V : ℕ → Submodule 𝕂 (Fin (2*m) → 𝕂)) (f : ℕ → Fin (2*m) → 𝕂),
      IsWeakGreedy F γ V f →
      subspaceError F (V m) = 1 ∧
      ∀ j < 2*m, subspaceError F (V j) = 1 ∧ f j ∈ F ∧ f j ∉ V j

def banach_gap_unbounded : Prop :=
  ∀ (𝕂 : Type u) [RCLike 𝕂] (γ : ℝ), 0 < γ → γ ≤ 1 → ∀ (C : ℝ) (N : ℕ),
    ∃ k ≥ N, let m : ℕ := 2 ^ k
             let F := Set.range (fun i : Fin (2*m) => Pi.single i (1 : 𝕂))
             ∃ (V : ℕ → Submodule 𝕂 (Fin (2*m) → 𝕂)) (f : ℕ → Fin (2*m) → 𝕂),
               IsWeakGreedy F γ V f ∧ C * kolmogorovWidth 𝕂 F m < subspaceError F (V m)

end Specs.JointExpansions.AN13

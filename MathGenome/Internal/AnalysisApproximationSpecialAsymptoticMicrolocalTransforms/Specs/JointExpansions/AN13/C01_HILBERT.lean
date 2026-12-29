import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.Best
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

open scoped InnerProductSpace

namespace Specs.JointExpansions.AN13
universe u v

def hilbertProjection : Prop :=
  ∀ (𝕜 : Type u) (H : Type v) [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H],
    letI := InnerProductSpace.rclikeToReal 𝕜 H
    ∀ (C : Set H), C.Nonempty → IsClosed C → Convex ℝ C →
      ∀ f : H, (∃! p, IsBest f C p) ∧
        ∀ p : H, IsBest f C p ↔ p ∈ C ∧ ∀ v ∈ C, RCLike.re ⟪f - p, v - p⟫_𝕜 ≤ 0

def hilbertSubspaceProjection : Prop :=
  ∀ (𝕜 : Type u) (H : Type v) [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] (V : Submodule 𝕜 H),
    IsClosed (V : Set H) → ∀ f : H, (∃! p, IsBest f (V : Set H) p) ∧
      ∀ p : H, (IsBest f (V : Set H) p ↔ p ∈ V ∧ ∀ w ∈ V, ⟪f - p, w⟫_𝕜 = 0) ∧
        (IsBest f (V : Set H) p → ∀ v ∈ V, ‖f - v‖ ^ 2 = ‖f - p‖ ^ 2 + ‖p - v‖ ^ 2)

end Specs.JointExpansions.AN13

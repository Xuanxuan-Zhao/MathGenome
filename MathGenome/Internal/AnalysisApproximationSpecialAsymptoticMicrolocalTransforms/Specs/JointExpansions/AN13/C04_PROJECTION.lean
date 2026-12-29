import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.FiniteProjection
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

open scoped InnerProductSpace Topology
open Filter

namespace Specs.JointExpansions.AN13
universe u v

/-- Chapter 4 uses first-slot linearity, so its coefficient is ⟪e j, f⟫ in Lean. -/
def orthonormalProjection : Prop :=
  ∀ (𝕜 : Type u) (H : Type v) [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] (e : ℕ → H), Orthonormal 𝕜 e →
    let V := (Submodule.span 𝕜 (Set.range e)).topologicalClosure
    let S := fun (f : H) (n : ℕ) => ∑ j ∈ Finset.range (n + 1), ⟪e j, f⟫_𝕜 • e j
    (∀ (f : H) (n : ℕ),
      let W := Submodule.span 𝕜 (e '' (Finset.range (n + 1) : Set ℕ))
      IsBest f (W : Set H) (S f n) ∧ (∀ q, IsBest f (W : Set H) q → q = S f n) ∧
        ‖f - S f n‖ ^ 2 = ‖f‖ ^ 2 - ∑ j ∈ Finset.range (n + 1), ‖⟪e j, f⟫_𝕜‖ ^ 2) ∧
    (∀ f : H, Tendsto (S f) atTop (𝓝 (V.starProjection f))) ∧
    (V = ⊤ ↔ ∀ f : H, V.starProjection f = f) ∧
    (V = ⊤ ↔ ∀ f : H, HasSum (fun j => ‖⟪e j, f⟫_𝕜‖ ^ 2) (‖f‖ ^ 2))

end Specs.JointExpansions.AN13

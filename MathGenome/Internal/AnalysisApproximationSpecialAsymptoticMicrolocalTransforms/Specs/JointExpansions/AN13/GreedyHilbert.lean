import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.Greedy
import Mathlib.Analysis.InnerProductSpace.PiL2

open scoped InnerProductSpace
namespace Specs.JointExpansions.AN13
universe u v

def greedyHilbert : Prop :=
  ∀ {𝕂 : Type u} [RCLike 𝕂] {X : Type v} [NormedAddCommGroup X]
    [InnerProductSpace 𝕂 X] [CompleteSpace X] {F : Set X} {γ : ℝ}
    {V : ℕ → Submodule 𝕂 X} {f : ℕ → X}, IsWeakGreedy F γ V f →
    ∀ N K : ℕ, (∀ i : Fin K, 0 < subspaceError F (V (N + i.val))) →
    ∃ L : X →L[𝕂] EuclideanSpace 𝕂 (Fin K),
      (∀ x, ‖L x‖ ≤ ‖x‖) ∧ (∀ x ∈ V N, L x = 0) ∧
      (∀ i j : Fin K, i < j → L (f (N + i.val)) j = 0) ∧
      (∀ i : Fin K, γ * subspaceError F (V (N + i.val)) ≤ ‖L (f (N + i.val)) i‖) ∧
      (∀ i : Fin K, ‖L (f (N + i.val))‖ ≤ subspaceError F (V N)) ∧
      ∃ p e : Fin K → X, Orthonormal 𝕂 e ∧
        (∀ i, IsBest (f (N + i.val)) (V (N + i.val) : Set X) (p i)) ∧
        (∀ i, e i = (↑‖f (N + i.val) - p i‖ : 𝕂)⁻¹ • (f (N + i.val) - p i)) ∧
        ∀ x i, L x i = ⟪e i, x⟫_𝕂

end Specs.JointExpansions.AN13

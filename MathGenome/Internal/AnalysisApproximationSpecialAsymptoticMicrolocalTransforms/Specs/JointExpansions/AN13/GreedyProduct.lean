import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.Greedy
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.D02_DETERMINANT

namespace Specs.JointExpansions.AN13

def greedyProduct : Prop :=
  ∀ {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] {F : Set X} {γ : ℝ} {V : ℕ → Submodule 𝕜 X} {f : ℕ → X},
    IsWeakGreedy F γ V f →
    ∀ {N K m : ℕ}, 1 ≤ m → m < K →
    (∀ i : Fin K, 0 < subspaceError F (V (N + i.val))) →
    ∀ (L : X →L[𝕜] EuclideanSpace 𝕜 (Fin K)) (A R : ℝ), ‖L‖ ≤ A →
    (∀ i : Fin K, ‖L (f (N + i.val))‖ ≤ R) →
    ∀ G : Matrix (Fin K) (Fin K) 𝕜,
    (∀ i, WithLp.toLp 2 (G i) = L (f (N + i.val))) →
    (G.IsUpperTriangular ∨ G.IsLowerTriangular) →
    (∀ i, γ * subspaceError F (V (N + i.val)) ≤ ‖G i i‖) →
    (∏ i : Fin K, subspaceError F (V (N + i.val)) ^ 2) ≤
      (γ ^ (2 * K))⁻¹ * (((K : ℝ) * R ^ 2 / m) ^ m *
        ((K : ℝ) * A ^ 2 * kolmogorovWidth 𝕜 F m ^ 2 / ((K - m : ℕ) : ℝ)) ^ (K - m))

end Specs.JointExpansions.AN13

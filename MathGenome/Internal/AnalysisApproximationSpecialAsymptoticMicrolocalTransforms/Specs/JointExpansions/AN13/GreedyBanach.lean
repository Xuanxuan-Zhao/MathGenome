import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.Greedy
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace Specs.JointExpansions.AN13

/-- The rows of the Banach block matrix are the Euclidean vectors L (f (N+i)). -/
def greedyBanachBlock : Prop :=
  ∀ {𝕂 X : Type*} [RCLike 𝕂] [NormedAddCommGroup X] [NormedSpace 𝕂 X] [CompleteSpace X]
    {F : Set X} {γ : ℝ} {V : ℕ → Submodule 𝕂 X} {f : ℕ → X},
    IsWeakGreedy F γ V f → ∀ N K : ℕ,
    (∀ i : Fin K, 0 < subspaceError F (V (N + i.val))) →
    ∃ (L : X →L[𝕂] EuclideanSpace 𝕂 (Fin K)) (φ : Fin K → X →L[𝕂] 𝕂),
      (∀ x j, L x j = φ j x) ∧
      (∀ j, ‖φ j‖ = 1 ∧ (∀ v ∈ V (N + j.val), φ j v = 0) ∧
        φ j (f (N + j.val)) = (Metric.infDist (f (N + j.val)) (V (N + j.val) : Set X) : 𝕂)) ∧
      ‖L‖ ≤ Real.sqrt K ∧
      (∀ i j : Fin K, i < j → L (f (N + i.val)) j = 0) ∧
      (∀ i : Fin K, γ * subspaceError F (V (N + i.val)) ≤ ‖L (f (N + i.val)) i‖) ∧
      (∀ i j : Fin K, ‖L (f (N + i.val)) j‖ ≤ subspaceError F (V (N + j.val))) ∧
      (∀ i : Fin K, ‖L (f (N + i.val))‖ ^ 2 ≤
        ∑ j : Fin K, subspaceError F (V (N + j.val)) ^ 2)

end Specs.JointExpansions.AN13

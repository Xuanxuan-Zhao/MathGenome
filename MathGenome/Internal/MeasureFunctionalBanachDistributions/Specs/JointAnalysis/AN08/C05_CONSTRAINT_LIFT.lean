import Mathlib.Analysis.Normed.Module.DoubleDual

namespace JointAnalysis.AN08.Spec
universe u v

def constraintLift : Prop :=
  ∀ (𝕜 : Type u) (X : Type v) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (N m s : ℕ) (A : Fin m → Fin N → 𝕜) (f : Fin s → Fin N → X →L[𝕜] 𝕜)
    (y : Fin m → X) (b : Fin s → 𝕜) (M : ℝ)
    (ξ : Fin N → (X →L[𝕜] 𝕜) →L[𝕜] 𝕜), (∀ j, ‖ξ j‖ ≤ M) →
    (∀ i, ∑ j, A i j • ξ j = NormedSpace.inclusionInDoubleDual 𝕜 X (y i)) →
    (∀ l, ∑ j, ξ j (f l j) = b l) →
    ∀ ρ : ℝ, 0 < ρ →
      ∃ x : Fin N → X, (∀ j, ‖x j‖ ≤ M + ρ) ∧
        (∀ i, ∑ j, A i j • x j = y i) ∧ (∀ l, ∑ j, f l j (x j) = b l)

end JointAnalysis.AN08.Spec

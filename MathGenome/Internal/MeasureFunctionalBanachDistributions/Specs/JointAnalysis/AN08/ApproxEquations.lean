import Mathlib.Analysis.Normed.Module.DoubleDual

namespace JointAnalysis.AN08.ApproxEquations.Spec
universe u v

/-- Norm approximation for the combined finite equations with the original radius. -/
def mem_closure : Prop :=
  ∀ (𝕜 : Type u) (X : Type v) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (N m s : ℕ) (A : Fin m → Fin N → 𝕜) (f : Fin s → Fin N → X →L[𝕜] 𝕜)
    (y : Fin m → X) (b : Fin s → 𝕜) (M : ℝ), 0 ≤ M →
    ∀ ξ : Fin N → (X →L[𝕜] 𝕜) →L[𝕜] 𝕜, (∀ j, ‖ξ j‖ ≤ M) →
    (∀ i, ∑ j, A i j • ξ j = NormedSpace.inclusionInDoubleDual 𝕜 X (y i)) →
    (∀ l, ∑ j, ξ j (f l j) = b l) →
    ∀ L : (Fin N → X) →L[𝕜] ((Fin m → X) × (Fin s → 𝕜)),
    (∀ x, L x = ((fun i => ∑ j, A i j • x j), fun l => ∑ j, f l j (x j))) →
    (y, b) ∈ closure (L '' Metric.closedBall 0 M)

end JointAnalysis.AN08.ApproxEquations.Spec

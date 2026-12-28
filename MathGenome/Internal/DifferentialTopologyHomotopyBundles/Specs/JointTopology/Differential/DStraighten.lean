import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
open Set Filter Topology ContDiff
namespace JointTopology.Straightening
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The ambient error may have arbitrary values off W. For sheet coordinates it is
the graph error included in the remaining factors, independent of those factors.
Take P = 0 for a point and a = 1 or -1 for the two directions. -/
def straightenType : Prop :=
  ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (P : X →L[ℝ] X), (∀ x, P (P x) = P x) →
    ∀ (K W : Set X), IsCompact K → IsOpen W → K ⊆ W → (∀ x ∈ K, P x = x) →
    ∀ (f : X → X), ContDiffOn ℝ ∞ f W →
    (∀ x ∈ W, P x = x → f x = 0 ∧ ∀ v, P v = 0 → fderiv ℝ f x v = 0) →
    ∀ a : ℝ, ∃ (V : Set X) (C δ : ℝ), IsOpen V ∧ K ⊆ V ∧ V ⊆ W ∧ 0 < C ∧ 0 < δ ∧
      (∀ x ∈ V, ‖f x‖ ≤ C * ‖x - P x‖ ^ 2 ∧ ‖fderiv ℝ f x‖ ≤ C * ‖x - P x‖ ∧
        ‖(fderiv ℝ f x).comp P‖ ≤ C * ‖x - P x‖ ^ 2) ∧
      ∀ r : ℝ, 0 < r → r < δ → ∃ (β : X → ℝ) (D : X ≃ₜ X),
        ContDiff ℝ ∞ β ∧ (∀ x, β x ∈ Icc 0 1) ∧ HasCompactSupport β ∧
        tsupport β ⊆ W ∩ {x | ‖x - P x‖ ≤ 2*r} ∧
        (∀ x ∈ V, ‖x - P x‖ ≤ r → β x = 1) ∧
        (∀ x, D x = x + β x • (a • f x)) ∧ ContDiff ℝ ∞ D ∧ ContDiff ℝ ∞ D.symm ∧
        ∀ x, ‖fderiv ℝ (fun y => β y • (a • f y)) x‖ < 1/2

end JointTopology.Straightening

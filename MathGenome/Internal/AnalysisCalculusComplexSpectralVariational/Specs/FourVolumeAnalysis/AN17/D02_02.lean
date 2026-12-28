import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Convex.Basic

universe u
namespace Specs.FourVolumeAnalysis.AN17

/-- AN17-D02-02, including the symmetric characterization at every feasible point. -/
def stampacchia : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (K : Set H) (_ : K.Nonempty) (_ : IsClosed K) (_ : Convex ℝ K)
    (a : H →ₗ[ℝ] H →ₗ[ℝ] ℝ) (M α : ℝ)
    (_ : ∀ x y, |a x y| ≤ M * ‖x‖ * ‖y‖)
    (_ : 0 < α) (_ : ∀ x, α * ‖x‖ ^ 2 ≤ a x x) (ℓ : H →L[ℝ] ℝ),
    (∃! u : H, u ∈ K ∧ ∀ v ∈ K, ℓ (v - u) ≤ a u (v - u)) ∧
    ((∀ x y, a x y = a y x) → ∀ u ∈ K,
      ((∀ v ∈ K, ℓ (v - u) ≤ a u (v - u)) ↔
        ∀ v ∈ K, a u u / 2 - ℓ u ≤ a v v / 2 - ℓ v))

end Specs.FourVolumeAnalysis.AN17

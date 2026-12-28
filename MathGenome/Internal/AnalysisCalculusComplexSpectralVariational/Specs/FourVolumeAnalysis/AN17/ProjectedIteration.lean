import Mathlib.Analysis.InnerProductSpace.Dual
import MathGenome.Internal.VariationalMethods.VariationalNotes.Existence.HilbertProjection

open VariationalNotes.Existence
universe u
namespace Specs.FourVolumeAnalysis.AN17

def projectedIteration : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [Nontrivial H] (K : Set H) (hne : K.Nonempty) (hc : IsClosed K) (hv : Convex ℝ K)
    (a : H →ₗ[ℝ] H →ₗ[ℝ] ℝ) (M α : ℝ),
    (∀ x y, |a x y| ≤ M * ‖x‖ * ‖y‖) →
    0 < α → (∀ x, α * ‖x‖ ^ 2 ≤ a x x) →
    ∀ ℓ : H →L[ℝ] ℝ, ∃ (A : H →L[ℝ] H) (b : H),
      (∀ x y, inner ℝ (A x) y = a x y) ∧ (∀ y, inner ℝ b y = ℓ y) ∧ ‖A‖ ≤ M ∧
      ∀ τ : ℝ, 0 < τ → τ < 2 * α / M ^ 2 →
        let q := 1 - 2 * τ * α + τ ^ 2 * M ^ 2
        let r := Real.sqrt q
        let T := fun x => realProjection K hne hc hv (x - τ • A x + τ • b)
        0 ≤ q ∧ r < 1 ∧
        (∀ x y, ‖T x - T y‖ ≤ r * ‖x - y‖) ∧
        (∀ w, w = T w ↔ w ∈ K ∧ ∀ v ∈ K, ℓ (v - w) ≤ a w (v - w)) ∧
        ∀ w ∈ K, (∀ v ∈ K, ℓ (v - w) ≤ a w (v - w)) →
          ∀ x ∈ K, ∀ j : ℕ, ‖T^[j] x - w‖ ≤ r ^ j * ‖x - w‖

end Specs.FourVolumeAnalysis.AN17

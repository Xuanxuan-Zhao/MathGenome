import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvLattice
import Mathlib.Algebra.Order.Floor.Ring

namespace LocalUniformity.LatticeSliceSpec

open InvSizeSpec InvLatticeSpec
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

def sliceStatement : Prop :=
  ∀ (r C : ℕ), ∃ C' Cₙ : ℕ, ∀ (A : ℝ) (N d : ℕ),
    2 ≤ A → LongEnough A Cₙ N → ControlledCount A C d →
    ∀ (B : CoordinateSpace r →ₗ[ℝ] CoordinateSpace d)
      (b : CoordinateSpace d) (c : ℝ) (H : Finset (Fin r → ℤ)),
      ‖b‖ ≤ Q A C →
      (N : ℝ) ^ r / Q A C ≤ (H.card : ℝ) →
      (∀ h ∈ H, ∀ i, |h i| ≤ (N : ℤ)) →
      (∀ h ∈ H, ∃ k : ℤ,
        |c + ⟪b, WithLp.toLp 2 (fun j =>
          Int.fract (B (WithLp.toLp 2 (integerCast h)) j))⟫_ℝ - (k : ℝ)| ≤
          Q A C / (N : ℝ)) →
      ∃ W : Submodule ℝ (CoordinateSpace d),
        ControlledSubspace A C' (W.map (EuclideanSpace.equiv (Fin d) ℝ).toLinearMap) ∧
        (∀ i : Fin r, ∃ w ∈ W,
          Rj A C' N 1 (WithLp.ofLp (B (EuclideanSpace.single i 1) - w))) ∧
        ∀ w ∈ W, |⟪b, w⟫_ℝ| ≤ Q A C' * ‖w‖ / (N : ℝ)

end

end LocalUniformity.LatticeSliceSpec

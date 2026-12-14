import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.LatticeSlice

namespace LocalUniformity.InvBracketSliceSpec

open InvSizeSpec InvLatticeSpec
open scoped BigOperators InnerProductSpace RealInnerProductSpace

noncomputable section

/-- The bracket-phase consequence of the lattice slice, with arbitrary real
linear coefficients and a controlled rational basis for the projected space. -/
def bracketSliceStatement : Prop :=
  ∀ (r C : ℕ), ∃ C' Cₙ : ℕ, ∀ (A : ℝ) (N d : ℕ),
    2 ≤ A → LongEnough A Cₙ N → ControlledCount A C d →
    ∀ (v : Fin r → CoordinateSpace d) (a : CoordinateSpace d)
      (c : ℝ) (u : Fin r → ℝ) (H : Finset (Fin r → ℤ)),
      ‖a‖ ≤ Q A C →
      (N : ℝ) ^ r / Q A C ≤ (H.card : ℝ) →
      (∀ h ∈ H, ∀ i, |h i| ≤ (N : ℤ)) →
      (∀ h ∈ H, ∃ k : ℤ,
        |c + ∑ i, u i * (h i : ℝ) +
          ⟪a, WithLp.toLp 2 (fun j =>
            Int.fract ((∑ i, (h i : ℝ) • v i) j))⟫_ℝ - (k : ℝ)| ≤
          Q A C / (N : ℝ)) →
      ∃ (L : Submodule ℝ (Fin d → ℝ)) (m : ℕ) (M : Matrix (Fin d) (Fin m) ℚ),
        ControlledCount A C' d ∧ ControlledCount A C' m ∧
        (∀ j t, (rationalHeight (M j t) : ℝ) ≤ Q A C') ∧
        LinearIndependent ℝ (fun t j => (M j t : ℝ)) ∧
        Submodule.span ℝ (Set.range (fun t j => (M j t : ℝ))) = L ∧
        (∀ i : Fin r, ∃ w ∈ L, Rj A C' N 1 (WithLp.ofLp (v i) - w)) ∧
        ∀ t : Fin m, Rj A C' N 1 (fun _ : Fin 1 =>
          ⟪a, WithLp.toLp 2 (fun j => (M j t : ℝ))⟫_ℝ)

end

end LocalUniformity.InvBracketSliceSpec

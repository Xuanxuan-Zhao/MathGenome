import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Shift

open Filter
open scoped BigOperators Topology

namespace ComplexShiftLimits.ResidualRoundingSpec

noncomputable section

/-- The affine prime distance to the trivial character at twist zero. -/
def distanceToOne (N : ℕ) (f : ShiftSpec.Positive → ℂ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
    (1 - (f ⟨max p 1, by omega⟩).re) / (p : ℝ)

/-- The mixed prefix mean for disk-valued completely multiplicative residuals
factors asymptotically at distinct fixed integer shifts. -/
def factorizationStatement : Prop :=
  ∀ {k : ℕ} (N : ℕ → ShiftSpec.Positive)
    (r : ℕ → Fin k → ShiftSpec.Positive → ℂ) (h : Fin k → ℤ),
    Tendsto (fun j => (N j : ℕ)) atTop atTop →
    Function.Injective h →
    (∀ j i, ShiftSpec.IsCompletelyMultiplicative (r j i)) →
    (∀ j i n, ‖r j i n‖ ≤ 1) →
    (∀ i (p : ShiftSpec.Positive), (p : ℕ).Prime →
      Tendsto (fun j => r j i p) atTop (𝓝 1)) →
    (∀ i, ∃ C : ℝ, ∀ j, distanceToOne (N j : ℕ) (r j i) ≤ C) →
    Tendsto (fun j =>
      (∑ n ∈ Finset.Icc 1 (N j : ℕ), ∏ i, ShiftSpec.extend (r j i) ((n : ℤ) + h i)) /
        ((N j : ℕ) : ℂ) -
      ∏ i, (∑ n ∈ Finset.Icc 1 (N j : ℕ), ShiftSpec.extend (r j i) (n : ℤ)) /
        ((N j : ℕ) : ℂ)) atTop (𝓝 0)

end
end ComplexShiftLimits.ResidualRoundingSpec

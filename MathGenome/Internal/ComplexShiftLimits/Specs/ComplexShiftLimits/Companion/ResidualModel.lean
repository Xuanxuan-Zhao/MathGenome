import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.AnalyticData

open Filter LocalUniformity
open scoped Topology

namespace ComplexShiftLimits.Companion.ResidualModelSpec

open AnalyticDataSpec (coefficient IsChoice model roughCutoff)

noncomputable section

/-- The bound in (L) persists on the prefix of length `⌊α N⌋`, with
an additive cost depending only on the dilation. -/
def boundedAtScaleStatement : Prop :=
  ∀ (N : ℕ → ℕ) (f : ℕ → ShiftSpec.Phase) (α C : ℝ),
    0 < α → ShiftLimits.Phase.RowConditions N f →
    (∀ j, ShiftSpec.delta (N j) (f j) 1 ≤ C) →
    ∀ j, ShiftSpec.delta ⌊α * (N j : ℝ)⌋₊ (f j) 1 ≤ C + 4 * α

/-- The nonzero-coefficient branch of the centring argument, on any sequence
of cutoffs (in particular on a reindexed subsequence). -/
def nonzeroModelStatement : Prop :=
  ∀ (N : ℕ → ℕ) (f : ℕ → ShiftSpec.Phase) (α : ℝ) (a : ℕ → ModelPair),
    0 < α → ShiftLimits.Phase.RowConditions N f →
    let X := fun j ↦ ⌊α * (N j : ℝ)⌋₊
    let c := fun j ↦ coefficient (f j).toArithmeticSequence (X j : ℝ) (a j)
    let g := fun j ↦ model (f j).toArithmeticSequence (X j : ℝ) (a j)
    (∀ᶠ j in atTop, IsChoice (f j).toArithmeticSequence (X j : ℝ) (a j)) →
    (∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, δ ≤ ‖c j‖) →
    (∀ᶠ j in atTop, (a j).xi = ModelSpec.zeroPair.xi) ∧
    Tendsto (fun j ↦ (a j).tau) atTop (𝓝 0) ∧
    ∃ w : ℕ → ShiftSpec.Phase,
      (∀ j p, p.Prime → w j p =
        if (p : ℝ) ≤ roughCutoff (X j : ℝ)
        then f j p * ShiftSpec.twist (-(a j).tau) p else 1) ∧
      ShiftLimits.Phase.PrimeConvergence w ∧
      (∀ᶠ j in atTop, ∀ n : ℕ, 0 < n →
        g j n = (ShiftSpec.twist (a j).tau * w j).toArithmeticSequence n) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ n : ℕ, X j < n → n ≤ 3 * X j →
        ‖g j n - (ShiftSpec.twist (a j).tau (X j) : ℂ) * (w j n : ℂ)‖ < ε)

/-- A vanishing coefficient makes the model term uniformly small on positive
integers, including every relevant window. -/
def negligibleModelStatement : Prop :=
  ∀ (f : ℕ → ShiftSpec.Phase) (X : ℕ → ℝ) (a : ℕ → ModelPair),
    let c := fun j ↦ coefficient (f j).toArithmeticSequence (X j) (a j)
    let g := fun j ↦ model (f j).toArithmeticSequence (X j) (a j)
    Tendsto (fun j ↦ ‖c j‖) atTop (𝓝 0) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ n : ℕ, 0 < n → ‖c j * g j n‖ < ε

end
end ComplexShiftLimits.Companion.ResidualModelSpec

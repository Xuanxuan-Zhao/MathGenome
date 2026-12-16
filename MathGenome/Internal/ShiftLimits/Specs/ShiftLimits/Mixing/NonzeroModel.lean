import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Phases.Phase
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ModelDefs

open Filter LocalUniformity
open scoped Topology

namespace ShiftLimits.NonzeroModelSpec

noncomputable section

/-- The annulus scale for a fixed dilation. -/
def scale (α : ℝ) (N : ℕ) : ℕ := ⌊α * (N : ℝ)⌋₊

/-- The phase retaining only the untwisted small-prime values. -/
def retained (f : Phase) (X : ℕ) (t : ℝ) : Phase :=
  Phase.ofPrimeValues (fun p ↦
    if (p : ℝ) ≤ modelCutoff (X : ℝ) then f p * Phase.twist (-t) p else 1)

def boundedAtScale : Prop :=
  ∀ (N : ℕ → ℕ) (f : ℕ → Phase) (α : ℝ),
    0 < α → Phase.RowConditions N f →
    Phase.BoundedPrimeDistance (fun j ↦ scale α (N j)) f

def nonzeroModel : Prop :=
  ∀ (N : ℕ → ℕ) (f : ℕ → Phase) (α : ℝ) (a : ℕ → ModelPair),
    0 < α → Phase.RowConditions N f →
    let X := fun j ↦ scale α (N j)
    let g := fun j ↦ ModelSpec.model (f j).toArithmeticSequence (X j : ℝ) (a j)
    let w := fun j ↦ retained (f j) (X j) (a j).tau
    (∀ᶠ j in atTop, ModelSpec.IsChoice (f j).toArithmeticSequence (X j : ℝ) (a j)) →
    (∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop,
      δ ≤ ‖ModelSpec.coefficient (f j).toArithmeticSequence (X j : ℝ) (a j)‖) →
    (∀ᶠ j in atTop, (a j).xi = ModelSpec.zeroPair.xi) ∧
    Tendsto (fun j ↦ (a j).tau) atTop (𝓝 0) ∧
    (∀ j p : ℕ, p.Prime → (modelCutoff (X j : ℝ) < (p : ℝ)) → w j p = 1) ∧
    Phase.PrimeConvergence w ∧
    (∀ᶠ j in atTop, ∀ n : ℕ, 0 < n →
      g j n = (Phase.twist (a j).tau * w j).toArithmeticSequence n) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ n : ℕ, X j < n → n ≤ 3 * X j →
      ‖g j n - (Phase.twist (a j).tau (X j) : ℂ) * (w j n : ℂ)‖ < ε)

end
end ShiftLimits.NonzeroModelSpec

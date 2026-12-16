import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Arithmetic.PowerData
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Phases.ValuationCost

open Filter

namespace ShiftLimits.EmbedRowsSpec

/-- A varying row limit can be recovered as the actual residual of a fixed phase
with least admissible power one. Stage `s` corresponds to stage `s + 1` in the paper. -/
def statement : Prop :=
  ∀ (g : ℕ → Phase) (N : ℕ → ℕ+) (G : ProcessSpec.ProcessLaw Circle),
    Phase.PrimeConvergence g →
    Phase.BoundedPrimeDistance (fun j => (N j : ℕ)) g →
    ProcessSpec.IsShiftLimitAlong (fun j => (g j).circleExtend) N G →
    ∃ (f : Phase) (d : PowerDataSpec.PositivePowerData f N),
      d.power = 1 ∧ d.approximation.character.level = 1 ∧ d.persistent = 1 ∧
      (∀ s : ℕ,
        let j := d.approximation.subsequence s
        let b := PowerDataSpec.powerResidual d s
        let ε := (1 / 2 : ℝ) ^ (s + 1)
        |d.approximation.frequency s| ≤ (N j : ℝ) ^ (1 / (s + 1 : ℝ)) ∧
        ValuationCostSpec.primeCost (N j) b (g j) < ε ∧
        ValuationCostSpec.average (N j) (fun n => ‖(b n : ℂ) - (g j n : ℂ)‖) ≤ ε ∧
        Phase.delta (N j) b (g j) ≤ 2 * ε) ∧
      Phase.PrimeConvergence (PowerDataSpec.powerResidual d) ∧
      Phase.BoundedPrimeDistance (fun s => (N (d.approximation.subsequence s) : ℕ))
        (PowerDataSpec.powerResidual d) ∧
      ProcessSpec.IsShiftLimitAlong (fun s => (PowerDataSpec.powerResidual d s).circleExtend)
        (N ∘ d.approximation.subsequence) G

end ShiftLimits.EmbedRowsSpec

import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.FactorialIntensity

open MeasureTheory
open scoped ENNReal BigOperators

namespace ComplexShiftLimits.PartitionRemainderSpec

open ShiftLimits.ListsSpec (LengthSequence rankedLengths)
open ShiftLimits.StickIntensitySpec (simplexIntensity)

noncomputable section

/-- Delete precisely the selected indices, retaining all other occurrences
of the lengths, and put the remaining lengths in decreasing order. -/
def remainingLengths {k : ℕ} (e : Fin k ↪ ℕ) (a : LengthSequence) : LengthSequence :=
  rankedLengths (fun j => if j ∈ Set.range e then 0 else a j)

abbrev remainingLengthsType := type_of% @remainingLengths

/-- The factorial sampling identity jointly with the ranked residual partition.
The inner integral draws a fresh Poisson–Dirichlet partition independently of
the selected sizes, and gives it the mass left by those sizes. -/
def factorialRemainderStatement : Prop :=
  ∀ (k : ℕ), 0 < k →
    ∀ (F : ((Fin k → ℝ) × LengthSequence) → ℝ≥0∞), Measurable F →
    (∫⁻ a, ∑' e : Fin k ↪ ℕ, F ((fun i => a (e i)), remainingLengths e a)
      ∂(NoiseSpec.poissonDirichletOne : Measure LengthSequence)) =
    ∫⁻ x, ∫⁻ a, F (x, (1 - ∑ i, x i) • a)
      ∂(NoiseSpec.poissonDirichletOne : Measure LengthSequence) ∂simplexIntensity 0 k

end

end ComplexShiftLimits.PartitionRemainderSpec

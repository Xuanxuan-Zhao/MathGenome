import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Phases.Phase
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Prediction.SharedSignLaw

open Filter MeasureTheory
open scoped Topology BigOperators

namespace ShiftLimits.PrescribedErrorSpec

open ProcessSpec StructureSpec SharedSignLawSpec ErasureSpec

/-- The single completely multiplicative function and its strictly increasing
ordinary sampling cutoffs realize the specified shared-phase law. -/
def realizationStatement : Prop :=
  ∀ c : Set.Ioo (0 : ℝ) 1, ∃ (f : Phase) (N : ℕ → ℕ+),
    StrictMono N ∧ IsShiftLimitAlong (fun _ ↦ f.circleExtend) N (sharedSignLaw c)

/-- Every parameter in the open unit interval is the prediction gain of such
a limit, with Haar marginals and mean squared prediction error (1-c^2). -/
def predictionStatement : Prop :=
  ∀ c : Set.Ioo (0 : ℝ) 1, ∃ (f : Phase) (N : ℕ → ℕ+),
    StrictMono N ∧ IsShiftLimitAlong (fun _ ↦ f.circleExtend) N (sharedSignLaw c) ∧
    Stationary (sharedSignLaw c) ∧
    (∀ i, marginal i (sharedSignLaw c) = circleHaar) ∧
    EntropySpec.processEntropy (constantPhaseLaw circleHaar) = 0 ∧
    let Y := constantPhaseLaw circleHaar
    let ν := biasedSignLaw c
    ‖MomentsSpec.fourierMoment ν 1‖ = (c : ℝ) ∧
    (∀ᵐ p ∂(productRealization Y ν).toMeasure, ∀ i : ℤ, Tendsto
      (fun n : ℕ =>
        (∑ k ∈ Finset.range n, (multiplyPaths p (i - ((k : ℤ) + 1)) : ℂ)) / (n : ℂ))
      atTop (𝓝 ((c : ℝ) * (p.1 i : ℂ)))) ∧
    (∀ᵐ p ∂(productRealization Y ν).toMeasure, ∀ (i : ℤ) (past : Bool),
      phaseMean Y ν past i p = (c : ℝ) * (p.1 i : ℂ) ∧
      ‖phaseMean Y ν past i p‖ = (c : ℝ)) ∧
    (∀ i, ∫ p, ‖(multiplyPaths p i : ℂ) - phaseMean Y ν true i p‖ ^ 2
      ∂(productRealization Y ν).toMeasure = 1 - (c : ℝ) ^ 2)

end ShiftLimits.PrescribedErrorSpec

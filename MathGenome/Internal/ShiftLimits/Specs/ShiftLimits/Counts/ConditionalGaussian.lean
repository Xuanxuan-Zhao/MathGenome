import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Counts.GaussianMarginal
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Filter MeasureTheory Matrix
open scoped BigOperators Topology RealInnerProductSpace

namespace ShiftLimits.ConditionalGaussianSpec

noncomputable section

/-- Delete every mark on a count prime, leaving the other marks untouched. -/
def deleteCountMarks {d : ℕ} (B : Finset ℕ) (b : ℕ → MarksSpec.MarkVector d)
    (p : ℕ) : MarksSpec.MarkVector d :=
  if p ∈ B then 0 else b p

/-- The uniform law on the multiples of the product in the positive sample interval.
For (1 ≤ P ≤ N), this is the conditional law of the uniform sample given (P ∣ U_N). -/
def conditionalPrefix (N : ℕ+) (P : ℕ) : Measure ℕ :=
  ProbabilityTheory.uniformOn (Set.Icc 1 (N : ℕ) ∩ {n | P ∣ n})

/-- Deleting marks on count primes preserves the mark hypotheses with the same
covariance and changes the observation at the sampled integer by a vanishing L¹ error. -/
def deletionStatement : Prop :=
  ∀ {N : ℕ → ℕ+} {r d : ℕ} (counts : MarksSpec.CountData N r)
    (data : MarksSpec.MarkData N d),
    let b := fun j => deleteCountMarks (MarksSpec.countBinsUnion (counts.bins j)) (data.marks j)
    (∃ deleted : MarksSpec.MarkData N d, deleted.marks = b ∧
      deleted.covariance = data.covariance) ∧
    Tendsto (fun j => ∫ n, ‖MarksSpec.centeredMarkSum (N j) (data.marks j) n -
      MarksSpec.centeredMarkSum (N j) (b j) n‖ ∂(ProcessSpec.uniformPrefix (N j) : Measure ℕ))
      atTop (𝓝 0)

/-- The conditional characteristic functions after deletion converge uniformly over
products of distinct count primes in the indicated range. The empty set gives product one. -/
def convergenceStatement : Prop :=
  ∀ {N : ℕ → ℕ+} {r d : ℕ} (counts : MarksSpec.CountData N r)
    (data : MarksSpec.MarkData N d) (v : MarksSpec.MarkVector d)
    (η : ℝ), 0 < η → η < 1 / 2 →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      ∀ S : Finset ℕ, S ⊆ MarksSpec.countBinsUnion (counts.bins j) →
        let P := ∏ p ∈ S, p
        (P : ℝ) ≤ (N j : ℝ) ^ (1 - η) →
        ‖(∫ n, Complex.exp ((↑⟪v, MarksSpec.centeredMarkSum (N j)
            (deleteCountMarks (MarksSpec.countBinsUnion (counts.bins j)) (data.marks j)) n⟫ : ℂ) *
              Complex.I) ∂conditionalPrefix (N j) P) -
          Complex.exp (-(↑(v ⬝ᵥ data.covariance *ᵥ v) : ℂ) / 2)‖ < ε

end

end ShiftLimits.ConditionalGaussianSpec

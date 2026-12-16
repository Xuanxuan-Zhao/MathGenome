import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Ranked.Lists
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.Order.Floor.Semiring

open Filter MeasureTheory
open scoped ENNReal Topology

namespace ShiftLimits.ListTailsSpec

open ListsSpec

private noncomputable abbrev law : Measure LengthSequence := poissonDirichletOne

/-- The expected mass of all pieces at most the cutoff, represented by the
ℓ¹ error of retaining the pieces strictly above it. -/
def meanDiscardedMassStatement : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 →
    Integrable (fun a => ‖a - truncateLengths δ a‖) law ∧
    (∫ a, ‖a - truncateLengths δ a‖ ∂law) = δ

/-- Markov's bound for the probability of discarding at least a given mass. -/
def discardedMassBoundStatement : Prop :=
  ∀ δ ε : ℝ, 0 < δ → δ < 1 → 0 < ε →
    law {a | ε ≤ ‖a - truncateLengths δ a‖} ≤ ENNReal.ofReal (δ / ε)

/-- The discarded mass tends to zero in probability as the cutoff decreases to zero. -/
def discardedMassTendstoStatement : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun δ => law {a | ε ≤ ‖a - truncateLengths δ a‖})
      (𝓝[Set.Ioo (0 : ℝ) 1] 0) (𝓝 0)

/-- A decreasing nonnegative sequence of mass at most one has no entries
strictly above the cutoff past rank ⌊1/δ⌋. Indices start at zero. -/
def rankedEntryLeCutoffStatement : Prop :=
  ∀ (a : LengthSequence) (δ : ℝ), (∀ i, 0 ≤ a i) → Antitone (fun i => a i) →
    (∑' i, a i) ≤ 1 → 0 < δ →
    ∀ k : ℕ, ⌊1 / δ⌋₊ ≤ k → a k ≤ δ

end ShiftLimits.ListTailsSpec

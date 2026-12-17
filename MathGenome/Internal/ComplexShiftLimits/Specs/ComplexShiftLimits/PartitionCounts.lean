import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Noise
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Ranked.BinLaws
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open Filter MeasureTheory Set
open scoped Topology

namespace ComplexShiftLimits.PartitionCountsSpec

open ShiftLimits.ListsSpec ShiftLimits.BinLawsSpec

/-- Nonnegative decreasing lists of total mass at most one, with zero padding. -/
def RankedPartition (a : LengthSequence) : Prop :=
  (∀ i, 0 ≤ a i) ∧ Antitone (fun i => a i) ∧ (∑' i, a i) ≤ 1

noncomputable def countMass {r : ℕ} (B : Fin r → Set ℝ) (x : Fin r → ℕ)
    (μ : FiniteMeasure LengthSequence) : ℝ :=
  (μ : Measure LengthSequence).real {a | stickBinCounts B a = x}

noncomputable def countMoment {r : ℕ} (B : Fin r → Set ℝ) (k : Fin r → ℕ)
    (μ : FiniteMeasure LengthSequence) : ℝ :=
  ∫ a, (mixedFactorial k (stickBinCounts B a) : ℝ) ∂(μ : Measure LengthSequence)

/-- Joint count laws converge for every disjoint interval family separated from zero. -/
def CountsConverge (μ : ℕ → FiniteMeasure LengthSequence)
    (ν : FiniteMeasure LengthSequence) : Prop :=
  ∀ (δ : ℝ), 0 < δ → δ < 1 → ∀ (r : ℕ) (B : Fin r → Set ℝ), IsBinning δ B →
    ∀ x, Tendsto (fun n => countMass B x (μ n)) atTop (𝓝 (countMass B x ν))

/-- All mixed falling factorial moments on the bounded count lattices. -/
def MomentsConverge (μ : ℕ → FiniteMeasure LengthSequence)
    (ν : FiniteMeasure LengthSequence) : Prop :=
  ∀ (δ : ℝ), 0 < δ → δ < 1 → ∀ (r : ℕ) (B : Fin r → Set ℝ), IsBinning δ B →
    ∀ k, Tendsto (fun n => countMoment B k (μ n)) atTop (𝓝 (countMoment B k ν))

def countConvergenceIffMomentsStatement : Prop :=
  ∀ (μ : ℕ → FiniteMeasure LengthSequence) (ν : FiniteMeasure LengthSequence),
    (∀ n, ∀ᵐ a ∂(μ n : Measure LengthSequence), RankedPartition a) →
    (∀ᵐ a ∂(ν : Measure LengthSequence), RankedPartition a) →
    (CountsConverge μ ν ↔ MomentsConverge μ ν)

def partitionLawDeterminedStatement : Prop :=
  ∀ (μ ν : FiniteMeasure LengthSequence),
    (∀ᵐ a ∂(μ : Measure LengthSequence), RankedPartition a) →
    (∀ᵐ a ∂(ν : Measure LengthSequence), RankedPartition a) →
    (∀ (δ : ℝ), 0 < δ → δ < 1 → ∀ (r : ℕ) (B : Fin r → Set ℝ), IsBinning δ B →
      ∀ k, countMoment B k μ = countMoment B k ν) →
    μ = ν

/-- Determination jointly with an already selected tuple, using its measurable
restrictions and the count moments of the remaining list. -/
def restrictedPartitionLawDeterminedStatement : Prop :=
  ∀ (s : ℕ) (μ ν : FiniteMeasure ((Fin s → ℝ) × LengthSequence)),
    (∀ᵐ z ∂(μ : Measure ((Fin s → ℝ) × LengthSequence)), RankedPartition z.2) →
    (∀ᵐ z ∂(ν : Measure ((Fin s → ℝ) × LengthSequence)), RankedPartition z.2) →
    (∀ (A : Set (Fin s → ℝ)), MeasurableSet A →
      ∀ (δ : ℝ), 0 < δ → δ < 1 → ∀ (r : ℕ) (B : Fin r → Set ℝ), IsBinning δ B →
      ∀ k, (∫ z, (A.indicator fun _ => (mixedFactorial k (stickBinCounts B z.2) : ℝ)) z.1
          ∂(μ : Measure ((Fin s → ℝ) × LengthSequence))) =
        (∫ z, (A.indicator fun _ => (mixedFactorial k (stickBinCounts B z.2) : ℝ)) z.1
          ∂(ν : Measure ((Fin s → ℝ) × LengthSequence)))) →
    μ = ν

/-- Convergence of the count laws for all bins gives convergence of the
strictly retained lists, including at the continuity cutoffs. -/
def truncatedPartitionConvergenceStatement : Prop :=
  ∀ (μ : ℕ → FiniteMeasure LengthSequence) (ν : FiniteMeasure LengthSequence),
    (∀ n, ∀ᵐ a ∂(μ n : Measure LengthSequence), RankedPartition a) →
    (∀ᵐ a ∂(ν : Measure LengthSequence), RankedPartition a) →
    CountsConverge μ ν →
    ∀ δ : ℝ, 0 < δ → δ < 1 →
      Tendsto (fun n => (μ n).map (truncateLengths δ)) atTop
        (𝓝 (ν.map (truncateLengths δ)))

/-- Keep the pieces at or above the cutoff, including all ties at the endpoint. -/
noncomputable def truncateLengthsClosed (δ : ℝ) (a : LengthSequence) : LengthSequence := by
  classical
  exact packLengths (fun i => if δ ≤ a i then a i else 0)

abbrev truncateLengthsClosedType := type_of% @truncateLengthsClosed

/-- The closed cutoff has the same limiting law at a level carrying no part
of the limiting partition. -/
def closedTruncationConvergenceStatement : Prop :=
  ∀ (μ : ℕ → FiniteMeasure LengthSequence) (ν : FiniteMeasure LengthSequence),
    (∀ n, ∀ᵐ a ∂(μ n : Measure LengthSequence), RankedPartition a) →
    (∀ᵐ a ∂(ν : Measure LengthSequence), RankedPartition a) →
    CountsConverge μ ν →
    ∀ δ : ℝ, 0 < δ → (∀ᵐ a ∂(ν : Measure LengthSequence), ∀ i, a i ≠ δ) →
      Tendsto (fun n => (μ n).map (truncateLengthsClosed δ)) atTop
        (𝓝 (ν.map (truncateLengths δ)))

/-- Tail control in mean suffices for full ℓ¹ convergence. -/
def partitionConvergenceStatement : Prop :=
  ∀ (μ : ℕ → FiniteMeasure LengthSequence) (ν : FiniteMeasure LengthSequence),
    (∀ n, ∀ᵐ a ∂(μ n : Measure LengthSequence), RankedPartition a) →
    (∀ᵐ a ∂(ν : Measure LengthSequence), RankedPartition a) →
    CountsConverge μ ν →
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∀ᶠ n in atTop, (∫ a, ‖a - truncateLengths δ a‖
        ∂(μ n : Measure LengthSequence)) < ε) →
    Tendsto μ atTop (𝓝 ν)

/-- With no missing mass in the limiting list, the upper bound one on
the total mass makes the tail control automatic. -/
def partitionConvergenceOfMassOneStatement : Prop :=
  ∀ (μ : ℕ → FiniteMeasure LengthSequence) (ν : FiniteMeasure LengthSequence),
    (∀ n, ∀ᵐ a ∂(μ n : Measure LengthSequence), RankedPartition a) →
    (∀ᵐ a ∂(ν : Measure LengthSequence), RankedPartition a ∧ (∑' i, a i) = 1) →
    CountsConverge μ ν →
    Tendsto μ atTop (𝓝 ν)

end ComplexShiftLimits.PartitionCountsSpec

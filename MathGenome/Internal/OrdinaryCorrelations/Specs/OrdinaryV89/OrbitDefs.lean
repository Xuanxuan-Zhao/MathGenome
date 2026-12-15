import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ArithDefs
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Entropy
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Basic.ENNReal.BigOperators

open Filter
open scoped BigOperators ENNReal Topology

namespace OrdinaryV89

noncomputable section

/-- A nonempty closed interval of natural indices. Both endpoints are included. -/
structure IntegerInterval where
  lower : ℕ
  upper : ℕ
  lower_le_upper : lower ≤ upper

/-- The indices in the interval, whose least element is `I.lower`. -/
def IntegerInterval.indices (I : IntegerInterval) : Finset ℕ :=
  Finset.Icc I.lower I.upper

/-- A partition of the positive integer prefix `{1, …, N}`. -/
structure IntervalPartition (N : ℕ) where
  intervals : Finset IntegerInterval
  disjoint : (↑intervals : Set IntegerInterval).PairwiseDisjoint IntegerInterval.indices
  cover : intervals.biUnion IntegerInterval.indices = LocalUniformity.initialSegment N

/-- The number of nonempty intervals is `o(N)`. -/
def SublinearPartitionCount (P : (N : ℕ) → IntervalPartition N) : Prop :=
  Tendsto (fun N : ℕ => ((P N).intervals.card : ℝ) / N) atTop (𝓝 0)

/-- The ordinary orbit average with the point at time `n` in the term indexed by `n`. -/
def orbitAverage {Y : Type*} (T : Y → Y) (b : ArithmeticSequence)
    (f : Y → ℂ) (y : Y) (N : ℕ) : ℂ :=
  (∑ n ∈ LocalUniformity.initialSegment N, b n * f ((T^[n]) y)) / (N : ℂ)

/-- The weighted partition average for arbitrary complex-valued rows, as in
the definition of `𝒜_N` preceding the continuous prediction theorem. -/
def piecewiseAverageENNReal {Y : Type*} (T : Y → Y) (a : ArithmeticSequence)
    (G : ℕ → Y → ℂ) {N : ℕ} (P : IntervalPartition N) : ℝ≥0∞ :=
  (∑ I ∈ P.intervals,
    ⨆ y : Y, ENNReal.ofReal ‖∑ n ∈ I.indices, a n * G n ((T^[n - I.lower]) y)‖) /
      (N : ℝ≥0∞)

/-- The real-valued formula for the weighted partition average on bounded rows. -/
def piecewiseAverage {Y : Type*} (T : Y → Y) (a : ArithmeticSequence)
    (G : ℕ → Y → ℂ) {N : ℕ} (P : IntervalPartition N) : ℝ :=
  (∑ I ∈ P.intervals,
    ⨆ y : Y, ‖∑ n ∈ I.indices, a n * G n ((T^[n - I.lower]) y)‖) / (N : ℝ)

/-- Condition (O), pointwise orthogonality to every zero-entropy system. -/
def O (b : ArithmeticSequence) : Prop :=
  ∀ (Y : Type*) [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    (T : Y → Y), Continuous T → LocalUniformity.HasZeroOrbitBallEntropy T →
    ∀ (f : C(Y, ℂ)) (y : Y), Tendsto (orbitAverage T b f y) atTop (𝓝 0)

/-- Condition (M), piecewise orthogonality to every zero-entropy system. -/
def M (b : ArithmeticSequence) : Prop :=
  ∀ (Y : Type*) [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    (T : Y → Y), Continuous T → LocalUniformity.HasZeroOrbitBallEntropy T →
    ∀ (f : C(Y, ℂ)) (a : ArithmeticSequence), BoundedPeriodic a →
    ∀ (P : (N : ℕ) → IntervalPartition N), SublinearPartitionCount P →
      Tendsto (fun N => piecewiseAverage T a (fun n y => b n * f y) (P N)) atTop (𝓝 0)

namespace OrbitDefsSpec

def integerIntervalType := Type
abbrev integerIntervalValue := IntegerInterval
def intervalIndicesType := IntegerInterval → Finset ℕ
def intervalPartitionType := ℕ → Type
abbrev intervalPartitionValue := IntervalPartition
def sublinearPartitionCountType := ((N : ℕ) → IntervalPartition N) → Prop
def orbitAverageType := ∀ {Y : Type*}, (Y → Y) → ArithmeticSequence →
  (Y → ℂ) → Y → ℕ → ℂ
def piecewiseAverageENNRealType := ∀ {Y : Type*}, (Y → Y) → ArithmeticSequence →
  (ℕ → Y → ℂ) → {N : ℕ} → IntervalPartition N → ℝ≥0∞
def piecewiseAverageType := ∀ {Y : Type*}, (Y → Y) → ArithmeticSequence →
  (ℕ → Y → ℂ) → {N : ℕ} → IntervalPartition N → ℝ
def pointwiseOrthogonalityType := ArithmeticSequence → Prop
def piecewiseOrthogonalityType := ArithmeticSequence → Prop

def piecewiseAverageENNRealAgreementStatement : Prop :=
  ∀ {Y : Type*} (T : Y → Y) (a : ArithmeticSequence) (G : ℕ → Y → ℂ)
    {N : ℕ} (P : IntervalPartition N), 0 < N →
    (∀ I ∈ P.intervals, BddAbove (Set.range fun y : Y =>
      ‖∑ n ∈ I.indices, a n * G n ((T^[n - I.lower]) y)‖)) →
    piecewiseAverageENNReal T a G P = ENNReal.ofReal (piecewiseAverage T a G P)

def boundedOrbitRowsOfContinuousStatement : Prop :=
  ∀ {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    (T : Y → Y), Continuous T →
    ∀ (a : ArithmeticSequence) (G : ℕ → Y → ℂ), (∀ n, Continuous (G n)) →
      ∀ I : IntegerInterval, BddAbove (Set.range fun y : Y =>
        ‖∑ n ∈ I.indices, a n * G n ((T^[n - I.lower]) y)‖)

end OrbitDefsSpec

end
end OrdinaryV89

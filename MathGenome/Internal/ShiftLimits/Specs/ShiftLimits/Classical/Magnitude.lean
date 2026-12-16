import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.Magnitude
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SingleSign

open Filter
open scoped BigOperators Topology

namespace ShiftLimits.Classical.MagnitudeSpec

open OrdinaryV89
open OrdinaryV89.MagnitudeSpec
open OrdinaryV89.SingleSignSpec (magnitudePoint)

universe u

/-- For nonsummable radial deficit, the constant zero gives vanishing mean error. -/
def divergentStatement : Prop :=
  ∀ b : ArithmeticSequence, OneBounded b → (Multiplicative b ∨ ZeroOnPositive b) →
    ¬ Summable (radialPrimeLoss b) →
    Tendsto (radialPrefixAverage (fun n => ‖b n‖)) atTop (𝓝 0)

/-- The same zero approximation along any positive-slope integer affine form. -/
def affineDivergentStatement : Prop :=
  ∀ b : ArithmeticSequence, OneBounded b → (Multiplicative b ∨ ZeroOnPositive b) →
    ¬ Summable (radialPrimeLoss b) → ∀ L : AffineForm,
    Tendsto (radialPrefixAverage (fun n => ‖zeroExtend b (L.eval n)‖)) atTop (𝓝 0)

/-- Truncate the prime factors at P and their valuations at K. -/
def truncationStatement : Prop :=
  ∀ b : ArithmeticSequence, OneBounded b → Multiplicative b →
    Summable (radialPrimeLoss b) → ∀ P K : ℕ, 0 < P → 0 < K →
    RealPeriodicUnitInterval (truncatedMagnitude b P K) ∧
    UpperMeanLE (fun n => |‖b n‖ - truncatedMagnitude b P K n|)
      ((∑' p : ℕ, if P < p then radialPrimeLoss b p else 0) +
        (∑' p : ℕ, if p.Prime ∧ P < p then 1 / (p : ℝ) ^ 2 else 0) +
        ∑ p ∈ smallPrimes P, 1 / (p : ℝ) ^ K)

/-- In the affine comparison the errors at nonpositive arguments are discarded. -/
def affineBoundStatement : Prop :=
  ∀ (b : ArithmeticSequence) (r : ℕ → ℝ) (B : ℝ) (L : AffineForm),
    UpperMeanLE (fun n => |‖b n‖ - r n|) B →
    UpperMeanLE (affineError b r L) ((L.a : ℝ) * B)

def approximationStatement : Prop :=
  ∀ b : ArithmeticSequence, OneBounded b → (Multiplicative b ∨ ZeroOnPositive b) →
    ∀ ε : ℝ, 0 < ε → ∃ r : ℕ → ℝ, RealPeriodicUnitInterval r ∧
      ∀ᶠ N : ℕ in atTop, radialPrefixAverage (fun n => |‖b n‖ - r n|) N < ε

def affineApproximationStatement : Prop :=
  ∀ b : ArithmeticSequence, OneBounded b → (Multiplicative b ∨ ZeroOnPositive b) →
    ∀ (L : AffineForm) (ε : ℝ), 0 < ε → ∃ r : ℕ → ℝ, RealPeriodicUnitInterval r ∧
      ∀ᶠ N : ℕ in atTop,
        radialPrefixAverage (fun n => |‖zeroExtend b (L.eval n)‖ - r n|) N < ε

/-- Condition E gives the weighted partition test with the actual target magnitude exposed. -/
def magnitudePredictionStatement : Prop :=
  ∀ (b : ArithmeticSequence) (hb : OneBounded b), (Multiplicative b ∨ ZeroOnPositive b) → E b →
    ∀ (k : ℕ) (F : ExternalObservations k) (L : AffineForm),
      (∀ j, L.ratio ≠ (F.forms j).ratio) →
      ∀ (Y : Type u) [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
        (T : Y → Y), Continuous T → LocalUniformity.HasZeroOrbitBallEntropy T →
        ∀ (Φ : C(Set.Icc (0 : ℝ) 1 × ((Fin k → ↥K) × Y), ℂ))
          (a : ArithmeticSequence), BoundedPeriodic a →
          ∀ (partitions : (N : ℕ) → IntervalPartition N), SublinearPartitionCount partitions →
            Tendsto (fun N => piecewiseAverage T a
              (fun n y => zeroExtend b (L.eval n) *
                Φ (magnitudePoint b hb (L.eval n), F.point n, y))
              (partitions N)) atTop (𝓝 (0 : ℝ))

end ShiftLimits.Classical.MagnitudeSpec

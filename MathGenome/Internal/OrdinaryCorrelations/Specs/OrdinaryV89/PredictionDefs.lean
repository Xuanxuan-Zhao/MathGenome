import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.FormsDefs
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.OrbitDefs

open Filter
open scoped BigOperators Topology

namespace OrdinaryV89

noncomputable section

/-- The (k) fixed external observations in the continuous prediction theorem.
The forms can be proportional, and the family can be empty. -/
structure ExternalObservations (k : ℕ) where
  forms : Fin k → AffineForm
  factors : Fin k → ArithmeticSequence
  oneBounded : ∀ j, OneBounded (factors j)
  multiplicative : ∀ j, Multiplicative (factors j)

/-- The joint observation (Z_n) in the product of closed unit disks. -/
def ExternalObservations.point {k : ℕ} (F : ExternalObservations k) (n : ℤ) :
    Fin k → ↥K := fun j =>
  ⟨zeroExtend (F.factors j) ((F.forms j).eval n), by
    change ‖LocalUniformity.zeroExtend (F.factors j) ((F.forms j).eval n)‖ ≤ 1
    unfold LocalUniformity.zeroExtend
    split
    · rename_i h
      exact F.oneBounded j _ (by omega)
    · simp⟩

/-- Condition (P) for a target at (n). All external intercepts must be nonzero. -/
def P (b : ArithmeticSequence) : Prop :=
  ∀ (k : ℕ) (F : ExternalObservations k), (∀ j, (F.forms j).c ≠ 0) →
    ∀ Φ : C(Fin k → ↥K, ℂ),
      Tendsto (fun N : ℕ =>
        (∑ n ∈ LocalUniformity.initialSegment N, b n * Φ (F.point (n : ℤ))) /
          (N : ℂ)) atTop (𝓝 (0 : ℂ))

/-- The piecewise test in the continuous prediction theorem. Only the target
must be nonproportional to every external form. -/
def PiecewisePrediction (b : ArithmeticSequence) : Prop :=
  ∀ (k : ℕ) (F : ExternalObservations k) (L : AffineForm),
    (∀ j, L.ratio ≠ (F.forms j).ratio) →
    ∀ (Y : Type*) [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
      (T : Y → Y), Continuous T → LocalUniformity.HasZeroOrbitBallEntropy T →
      ∀ (Φ : C((Fin k → ↥K) × Y, ℂ)) (a : ArithmeticSequence), BoundedPeriodic a →
      ∀ (partitions : (N : ℕ) → IntervalPartition N), SublinearPartitionCount partitions →
        Tendsto (fun N =>
          piecewiseAverage T a
            (fun n y => zeroExtend b (L.eval (n : ℤ)) * Φ (F.point (n : ℤ), y))
            (partitions N)) atTop (𝓝 (0 : ℝ))

namespace PredictionDefsSpec

def externalObservationsType := ℕ → Type
abbrev externalObservationsValue := ExternalObservations
def externalObservationPointType := ∀ {k : ℕ}, ExternalObservations k → ℤ → Fin k → ↥K
def singleTargetPredictionType := ArithmeticSequence → Prop
def piecewisePredictionType := ArithmeticSequence → Prop

end PredictionDefsSpec

end

end OrdinaryV89

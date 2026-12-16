import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.Prediction
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.LocalAdjust

open OrdinaryV89 Filter
open scoped BigOperators Topology

namespace ShiftLimits.Classical.PredictionSpec

noncomputable section

universe u

/-- Positive-slope affine observations, with no restrictions among their ratios. -/
structure Observations (k : ℕ) where
  forms : Fin k → AffineForm
  factors : Fin k → ArithmeticSequence
  oneBounded : ∀ j, OneBounded (factors j)
  admissible : ∀ j, Multiplicative (factors j) ∨ ZeroOnPositive (factors j)

/-- The observation of a one-bounded function, extended by zero at nonpositive inputs. -/
def diskValue (f : ArithmeticSequence) (hf : OneBounded f) (n : ℤ) : ↥K :=
  ⟨zeroExtend f n, by
    change ‖LocalUniformity.zeroExtend f n‖ ≤ 1
    unfold LocalUniformity.zeroExtend
    split
    · exact hf _ (by omega)
    · simp⟩

def Observations.point {k : ℕ} (F : Observations k) (n : ℤ) : Fin k → ↥K :=
  fun j => diskValue (F.factors j) (F.oneBounded j) ((F.forms j).eval n)

def correlation {k : ℕ} (b : ArithmeticSequence) (F : Observations k)
    (Φ : C(Fin k → ↥K, ℂ)) (N : ℕ) : ℂ :=
  (∑ n ∈ LocalUniformity.initialSegment N, b n * Φ (F.point n)) / (N : ℂ)

def Cancels {k : ℕ} (b : ArithmeticSequence) (F : Observations k) : Prop :=
  ∀ Φ : C(Fin k → ↥K, ℂ), Tendsto (correlation b F Φ) atTop (𝓝 0)

def SingleTarget (b : ArithmeticSequence) : Prop :=
  ∀ (k : ℕ) (F : Observations k), (∀ j, (F.forms j).c ≠ 0) → Cancels b F

def AffineTarget (b : ArithmeticSequence) : Prop :=
  ∀ (k : ℕ) (F : Observations k) (L : AffineForm),
    (∀ j, L.ratio ≠ (F.forms j).ratio) →
    ∀ (Y : Type u) [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
      (T : Y → Y), Continuous T → LocalUniformity.HasZeroOrbitBallEntropy T →
      ∀ (Φ : C((Fin k → ↥K) × Y, ℂ)) (a : ArithmeticSequence), BoundedPeriodic a →
      ∀ (partitions : (N : ℕ) → IntervalPartition N), SublinearPartitionCount partitions →
        Tendsto (fun N => piecewiseAverage T a
          (fun n y => zeroExtend b (L.eval n) * Φ (F.point n, y))
          (partitions N)) atTop (𝓝 (0 : ℝ))

def continuousPredictionStatement : Prop :=
  ∀ (b : ArithmeticSequence), OneBounded b → Multiplicative b →
    (E b ↔ SingleTarget b) ∧ (SingleTarget b ↔ AffineTarget.{u} b)

def zeroPredictionStatement : Prop :=
  ∀ (b : ArithmeticSequence), ZeroOnPositive b →
    E b ∧ SingleTarget b ∧ AffineTarget.{u} b

/-- The mean change in squared loss relative to the zero predictor. -/
def squaredLossDifference {k : ℕ} (b : ArithmeticSequence) (F : Observations k)
    (G : C(Fin k → ↥K, ℂ)) (N : ℕ) : ℝ :=
  (∑ n ∈ LocalUniformity.initialSegment N,
    (‖b n - G (F.point n)‖ ^ 2 - ‖b n‖ ^ 2)) / (N : ℝ)

def predictorEnergy {k : ℕ} (F : Observations k)
    (G : C(Fin k → ↥K, ℂ)) (N : ℕ) : ℝ :=
  (∑ n ∈ LocalUniformity.initialSegment N, ‖G (F.point n)‖ ^ 2) / (N : ℝ)

def squaredLossExpansionStatement : Prop :=
  ∀ (b : ArithmeticSequence) (k : ℕ) (F : Observations k), Cancels b F →
    ∀ G : C(Fin k → ↥K, ℂ),
      Tendsto (fun N => squaredLossDifference b F G N - predictorEnergy F G N) atTop (𝓝 0)

def squaredLossCriterionStatement : Prop :=
  ∀ (b : ArithmeticSequence), OneBounded b → ∀ (k : ℕ) (F : Observations k),
    Cancels b F ↔
      (∀ G : C(Fin k → ↥K, ℂ), 0 ≤ liminf (squaredLossDifference b F G) atTop)

def dilationStatement : Prop := LocalAdjustSpec.dilationStatement

def supportedDivisionStatement : Prop := LocalAdjustSpec.supportedDivisionStatement

def twoObservationsStatement : Prop :=
  ∀ (b f g : ArithmeticSequence),
    OneBounded b → Multiplicative b → E b →
    ∀ (hf : OneBounded f) (hg : OneBounded g),
      (Multiplicative f ∨ ZeroOnPositive f) → (Multiplicative g ∨ ZeroOnPositive g) →
      ∀ Φ : C(↥K × ↥K, ℂ),
        Tendsto (fun N : ℕ =>
          (∑ n ∈ LocalUniformity.initialSegment N,
            b n * Φ (diskValue f hf ((n : ℤ) + 1), diskValue g hg (2 * (n : ℤ) - 1))) /
            (N : ℂ)) atTop (𝓝 0)

end

end ShiftLimits.Classical.PredictionSpec

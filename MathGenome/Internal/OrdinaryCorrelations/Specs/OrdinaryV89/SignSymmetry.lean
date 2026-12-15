import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SingleSign
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

open Filter MeasureTheory
open scoped Topology BigOperators ENNReal

namespace OrdinaryV89.SignSymmetrySpec

open SingleSignSpec
universe u

noncomputable section

abbrev SignVector (r : ℕ) := Fin r → SignedUnit

/-- Affine samples may include the identically zero function on positive integers. -/
structure AffineObservations (k : ℕ) where
  forms : Fin k → AffineForm
  factors : Fin k → ArithmeticSequence
  oneBounded : ∀ j, OneBounded (factors j)
  admissible : ∀ j, Multiplicative (factors j) ∨ ZeroOnPositive (factors j)

/-- Regard normalized multiplicative observations as admissible affine samples. -/
def AffineObservations.ofExternal {k : ℕ} (B : ExternalObservations k) :
    AffineObservations k :=
  ⟨B.forms, B.factors, B.oneBounded, fun j => Or.inl (B.multiplicative j)⟩

def AffineObservations.point {k : ℕ} (B : AffineObservations k) (n : ℤ) :
    Fin k → ↥K := fun j =>
  ⟨zeroExtend (B.factors j) ((B.forms j).eval n), by
    change ‖LocalUniformity.zeroExtend (B.factors j) ((B.forms j).eval n)‖ ≤ 1
    unfold LocalUniformity.zeroExtend
    split
    · rename_i h
      exact B.oneBounded j _ (by omega)
    · simp⟩

def targetPoint {r : ℕ} (B : AffineObservations r) (n : ℤ) : SignVector r :=
  fun i => signedPoint (B.factors i) (B.oneBounded i) ((B.forms i).eval n)

def RealTargets {r : ℕ} (B : AffineObservations r) : Prop :=
  ∀ i n, 0 < n → (B.factors i n).im = 0

def magnitude {r : ℕ} (x : SignVector r) : Fin r → Magnitude := fun i =>
  ⟨|(x i).val|, abs_nonneg _, abs_le.mpr (x i).property⟩

/-- A subset of the coordinates specifies exactly the negative signs. -/
def assignSigns {r : ℕ} (s : Finset (Fin r)) (m : Fin r → Magnitude) : SignVector r :=
  fun i => if i ∈ s then negative (positivePoint (m i)) else positivePoint (m i)

/-- The full family of weighted piecewise sign tests for a given tuple. -/
def SignTest {r : ℕ} (B : AffineObservations r) : Prop :=
  ∀ (k : ℕ) (Z : AffineObservations k),
    (∀ i j, (B.forms i).ratio ≠ (Z.forms j).ratio) →
    ∀ (Y : Type u) [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
      (T : Y → Y), Continuous T → LocalUniformity.HasZeroOrbitBallEntropy T →
      ∀ (F : C(SignVector r × ((Fin k → ↥K) × Y), ℂ))
        (a : ArithmeticSequence), BoundedPeriodic a →
        ∀ (partitions : (N : ℕ) → IntervalPartition N), SublinearPartitionCount partitions →
          Tendsto (fun N => piecewiseAverage T a
            (fun n y =>
              let x := targetPoint B n
              let z := Z.point n
              F (x, z, y) -
                (∑ s ∈ (Finset.univ : Finset (Fin r)).powerset,
                  F (assignSigns s (magnitude x), z, y)) / ((2 : ℂ) ^ r))
            (partitions N)) atTop (𝓝 (0 : ℝ))

def independentSignsStatement : Prop :=
  ∀ (r : ℕ) (B : AffineObservations r), RealTargets B →
    Function.Injective (fun i => (B.forms i).ratio) →
    (∀ i, E (B.factors i)) → SignTest.{u} B

def singleTargetConverseStatement : Prop :=
  ∀ B : AffineObservations 1, RealTargets B →
    (∀ L : AffineForm, SignTest.{u} { B with forms := fun _ => L }) → E (B.factors 0)

/-- The empirical probability of the first N+1 positive integer samples. -/
def empiricalLaw {Ω : Type*} [MeasurableSpace Ω] (sample : ℕ → Ω) (N : ℕ) :
    ProbabilityMeasure Ω :=
  ⟨((N + 1 : ℕ) : ℝ≥0∞)⁻¹ •
      ∑ n ∈ LocalUniformity.initialSegment (N + 1), Measure.dirac (sample n),
    ⟨by
      classical
      simp [Measure.smul_apply, Measure.finsetSum_apply, LocalUniformity.initialSegment,
        Nat.card_Icc, ENNReal.inv_mul_cancel]⟩⟩

/-- Any fixed-orbit empirical limit is its own symmetrization. The maps retain
the magnitude and all observations, and independently choose the coordinate
signs by a uniform subset of Fin r. -/
def empiricalSignLawStatement : Prop :=
  ∀ (r : ℕ) (B : AffineObservations r), RealTargets B →
    Function.Injective (fun i => (B.forms i).ratio) → (∀ i, E (B.factors i)) →
    ∀ (k : ℕ) (Z : AffineObservations k),
      (∀ i j, (B.forms i).ratio ≠ (Z.forms j).ratio) →
      ∀ (Y : Type u) [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
        [MeasurableSpace Y] [BorelSpace Y]
        (T : Y → Y), Continuous T → LocalUniformity.HasZeroOrbitBallEntropy T →
        ∀ (y : Y) (μ : ProbabilityMeasure (SignVector r × ((Fin k → ↥K) × Y)))
          (l : Filter ℕ) [l.NeBot], l ≤ atTop →
          Tendsto (empiricalLaw (fun n : ℕ => (targetPoint B n, Z.point n, (T^[n]) y))) l (𝓝 μ) →
          (μ : Measure _) =
            ((2 : ℝ≥0∞) ^ r)⁻¹ •
              ∑ s ∈ (Finset.univ : Finset (Fin r)).powerset,
                Measure.map (fun z : SignVector r × ((Fin k → ↥K) × Y) => (assignSigns s (magnitude z.1), z.2)) (μ : Measure _)

def magnitudeLawConvergenceStatement : Prop :=
  ∀ (r : ℕ) (B : AffineObservations r), RealTargets B →
    ∃ μ : ProbabilityMeasure (Fin r → Magnitude),
      Tendsto (empiricalLaw (fun n : ℕ => magnitude (targetPoint B n))) atTop (𝓝 μ)

def targetLawConvergenceStatement : Prop :=
  ∀ (r : ℕ) (B : AffineObservations r), RealTargets B →
    Function.Injective (fun i => (B.forms i).ratio) → (∀ i, E (B.factors i)) →
    ∃ μ : ProbabilityMeasure (SignVector r),
      Tendsto (empiricalLaw (fun n : ℕ => targetPoint B n)) atTop (𝓝 μ)

end
end OrdinaryV89.SignSymmetrySpec

import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ProductDefs

open Filter
open scoped BigOperators Topology

namespace OrdinaryV89.OrbitWordsSpec

universe u

/-- The words obtained from all positive starting indices and all orbit points. -/
def orbitWordFamily {Y : Type u} (T : Y → Y) (a : ArithmeticSequence)
    (f : Y → ℂ) : WordFamily :=
  fun m => Set.range fun p : {n : ℕ // 0 < n} × Y =>
    fun t : BlockIndex m => a (p.1.val + t.val) * f ((T^[t.val]) p.2)

def orbitWordFamilyType :=
  ∀ {Y : Type u}, (Y → Y) → ArithmeticSequence → (Y → ℂ) → WordFamily

def orbitWordGrowthStatement : Prop :=
  ∀ {Y : Type u} [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    (T : Y → Y), Continuous T → LocalUniformity.HasZeroOrbitBallEntropy T →
    ∀ (a : ArithmeticSequence), BoundedPeriodic a →
    ∀ (f : C(Y, ℂ)), LowCoveringGrowth (orbitWordFamily T a f)

def partitionWordEstimateStatement : Prop :=
  ∀ {Y : Type u} [Nonempty Y] (T : Y → Y)
    (B a : ArithmeticSequence), OneBounded B → OneBounded a →
    ∀ (f : Y → ℂ), (∀ y, ‖f y‖ ≤ 1) →
    ∀ {N : ℕ} (P : IntervalPartition N) {m : ℕ}, 0 < m →
      piecewiseAverage T a (fun n y => B n * f y) P ≤
        wordPrefixAverage B (orbitWordFamily T a f m) N +
          (2 * (m : ℝ)) * ((P.intervals.card : ℝ) / N)

def piecewiseOfWordCancellationStatement : Prop :=
  ∀ B : ArithmeticSequence, OneBounded B → WordCancellation B → M.{u} B

def uniformOrbitOfPiecewiseStatement : Prop :=
  ∀ B : ArithmeticSequence, M.{u} B →
    ∀ {Y : Type u} [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
      (T : Y → Y), Continuous T → LocalUniformity.HasZeroOrbitBallEntropy T →
      ∀ f : C(Y, ℂ),
        Tendsto (fun N : ℕ => ⨆ y : Y, ‖orbitAverage T B f y N‖) atTop (𝓝 0)

end OrdinaryV89.OrbitWordsSpec

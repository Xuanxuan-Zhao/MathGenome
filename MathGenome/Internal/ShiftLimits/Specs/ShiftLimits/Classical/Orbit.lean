import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ConcatEntropy
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CubesDefs
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CharacterDefs

open Filter
open scoped Topology

namespace ShiftLimits.Classical.OrbitSpec

open OrdinaryV89
open OrdinaryV89.ShiftClosure
open OrdinaryV89.ConcatEntropy (IsConcatenation shifts)

universe v

def pointwiseIffPiecewise : Prop :=
  ∀ b : ArithmeticSequence, OneBounded b → (O.{v} b ↔ M.{v} b)

def piecewiseImpliesOrdinary : Prop :=
  ∀ b : ArithmeticSequence, OneBounded b → M.{v} b → U b

def ordinaryImpliesLogarithmic : Prop :=
  ∀ b : ArithmeticSequence, OneBounded b → U b → C b

def piecewiseImpliesTwists : Prop :=
  ∀ b : ArithmeticSequence, OneBounded b → M.{v} b → T b

/-- The prefix loss is at most twice the old cutoff, plus one short-piece
threshold per interval of the new partition. -/
def concatenatedCorrelation : Prop :=
  ∀ {Y : Type v} [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    (S : Y → Y), Continuous S →
    ∀ (b a : ArithmeticSequence), OneBounded b → OneBounded a →
    ∀ (f : Y → ℂ), Continuous f → (∀ y, ‖f y‖ ≤ 1) →
    ∀ (P : (N : ℕ) → IntervalPartition N) (N : ℕ → ℕ),
      N 0 = 0 → StrictMono N →
      ∃ w : Word, (w 0 : ℂ) = 0 ∧ IsConcatenation S a f w ∧ ∀ k,
        (∑ I ∈ (P (N (k + 1))).intervals,
          ⨆ y : Y, ‖∑ n ∈ I.indices, b n * a n * f ((S^[n - I.lower]) y)‖) ≤
        (∑ n ∈ LocalUniformity.initialSegment (N (k + 1)), (b n * (w n : ℂ)).re) +
          (2 * (N k : ℝ) + (k + 1 : ℝ) * (P (N (k + 1))).intervals.card)

def concatenationZeroEntropy : Prop :=
  ∀ {Y : Type v} [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    (S : Y → Y), Continuous S → LocalUniformity.HasZeroOrbitBallEntropy S →
    ∀ (a : ArithmeticSequence), OneBounded a → BoundedPeriodic a →
    ∀ (f : Y → ℂ), Continuous f → (∀ y, ‖f y‖ ≤ 1) →
    ∀ w : Word, IsConcatenation S a f w →
      ∃ m : MetricSpace Word,
        m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
          (inferInstance : TopologicalSpace Word) ∧
        (∀ x y : Word, @dist Word m.toDist x y = wordDistance x y) ∧
        letI : MetricSpace Word := m
        let Z := ClosedWords (shifts w)
        Nonempty Z ∧ CompactSpace Z ∧
        ∃ R : Z → Z, (∀ x : Z, leftShift x.val = (R x).val) ∧
          Continuous R ∧ LocalUniformity.HasZeroOrbitBallEntropy R ∧
          Continuous (fun x : Z => (x.val 0 : ℂ))

def concatenationQuantitativeCovers : Prop :=
  ∀ {Y : Type v} [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    (S : Y → Y), Continuous S → LocalUniformity.HasZeroOrbitBallEntropy S →
    ∀ (a : ArithmeticSequence), OneBounded a → BoundedPeriodic a →
    ∀ (f : Y → ℂ), Continuous f → (∀ y, ‖f y‖ ≤ 1) →
    ∀ w : Word, IsConcatenation S a f w →
    ∀ r ε : ℝ, 0 < r → 0 < ε → ∃ D : ℝ, 1 ≤ D ∧
      ∀ K : ℕ, 8 < K → ∀ᶠ n : ℕ in atTop,
        ∃ A : Finset (Fin n → ℂ), PrefixCover (closure (shifts w)) r n A ∧
          (A.card : ℝ) ≤ Real.exp (ε * n) * D ^ (3 * n / K + 1) *
            ∑ j ∈ Finset.range (3 * n / K + 1), (n.choose j : ℝ)

def concatenationSubexponentialCovers : Prop :=
  ∀ {Y : Type v} [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    (S : Y → Y), Continuous S → LocalUniformity.HasZeroOrbitBallEntropy S →
    ∀ (a : ArithmeticSequence), OneBounded a → BoundedPeriodic a →
    ∀ (f : Y → ℂ), Continuous f → (∀ y, ‖f y‖ ≤ 1) →
    ∀ w : Word, IsConcatenation S a f w →
      HasSubexponentialPrefixCovers (closure (shifts w))

def dyadicWindowBound : Prop :=
  ∀ b : ArithmeticSequence, OneBounded b →
    ∀ (s m J : ℕ), 2 ≤ s → 1 ≤ J →
      Q s m b ((2 : ℝ) ^ J) ≤ limsup (dyadicCubeAverage s m b) atTop / Real.log 2

def logarithmicWindowLiminfBound : Prop :=
  ∀ b : ArithmeticSequence, OneBounded b →
    ∀ (s m : ℕ), 2 ≤ s →
      u s m b ≤ limsup (dyadicCubeAverage s m b) atTop / Real.log 2

def dyadicLimsupTendsto : Prop :=
  ∀ b : ArithmeticSequence, OneBounded b → U b →
    ∀ s : ℕ, 2 ≤ s →
      Tendsto (fun m : ℕ => limsup (dyadicCubeAverage s m b) atTop) atTop (𝓝 0)

end ShiftLimits.Classical.OrbitSpec

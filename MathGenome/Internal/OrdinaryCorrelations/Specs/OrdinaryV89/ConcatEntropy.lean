import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ShiftClosure

open Filter Set
open scoped Topology BigOperators

namespace OrdinaryV89.ConcatEntropy

open ShiftClosure

/-- All nonnegative shifts of a one-sided word. -/
def shifts (w : Word) : Set Word :=
  Set.range fun start : ℕ => fun j : ℕ => w (start + j)

/-- A concatenation into nonempty consecutive blocks, indexed by their cuts.
All nonzero blocks are phased periodic-weight orbit segments and their lengths
eventually exceed every fixed bound. The offset in the weight is zero-based,
so every evaluation is at a positive argument. -/
def IsConcatenation {Y : Type*} (T : Y → Y) (a : ArithmeticSequence)
    (f : Y → ℂ) (w : Word) : Prop :=
  ∃ cut : ℕ → ℕ, cut 0 = 0 ∧ StrictMono cut ∧
    (∀ i, (∀ j < cut (i + 1) - cut i, (w (cut i + j) : ℂ) = 0) ∨
      ∃ (u : ℂ) (offset : ℕ) (y : Y), ‖u‖ = 1 ∧
        ∀ j < cut (i + 1) - cut i,
          (w (cut i + j) : ℂ) = u * a (offset + j + 1) * f ((T^[j]) y)) ∧
    (∀ L : ℕ, ∀ᶠ i : ℕ in atTop,
      L ≤ cut (i + 1) - cut i ∨
        ∀ j < cut (i + 1) - cut i, (w (cut i + j) : ℂ) = 0)

namespace Spec

def shiftsType := Word → Set Word

def isConcatenationType := ∀ {Y : Type*}, (Y → Y) → ArithmeticSequence →
  (Y → ℂ) → Word → Prop

/-- The window count from Section 23, with a fixed factor for the initial prefix. -/
def quantitativeCoversStatement : Prop :=
  ∀ {Y : Type*} [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    (T : Y → Y), Continuous T → LocalUniformity.HasZeroOrbitBallEntropy T →
    ∀ (a : ArithmeticSequence), OneBounded a → BoundedPeriodic a →
    ∀ (f : Y → ℂ), Continuous f → (∀ y, ‖f y‖ ≤ 1) →
    ∀ w : Word, IsConcatenation T a f w →
    ∀ r e : ℝ, 0 < r → 0 < e → ∃ D : ℝ, 1 ≤ D ∧
      ∀ L : ℕ, 8 < L → ∃ P : ℝ, 1 ≤ P ∧ ∀ᶠ n : ℕ in atTop,
        ∃ A : Finset (Fin n → ℂ), PrefixCover (shifts w) r n A ∧
          (A.card : ℝ) ≤ P * (Real.exp (e * n) * D ^ (3 * n / L + 1) *
            ∑ j ∈ Finset.range (3 * n / L + 1), (n.choose j : ℝ))

def prefixCoversStatement : Prop :=
  ∀ {Y : Type*} [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    (T : Y → Y), Continuous T → LocalUniformity.HasZeroOrbitBallEntropy T →
    ∀ (a : ArithmeticSequence), OneBounded a → BoundedPeriodic a →
    ∀ (f : Y → ℂ), Continuous f → (∀ y, ‖f y‖ ≤ 1) →
    ∀ w : Word, IsConcatenation T a f w → HasSubexponentialPrefixCovers (shifts w)

def zeroEntropyStatement : Prop :=
  ∀ {Y : Type*} [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    (T : Y → Y), Continuous T → LocalUniformity.HasZeroOrbitBallEntropy T →
    ∀ (a : ArithmeticSequence), OneBounded a → BoundedPeriodic a →
    ∀ (f : Y → ℂ), Continuous f → (∀ y, ‖f y‖ ≤ 1) →
    ∀ w : Word, IsConcatenation T a f w →
      ∃ m : MetricSpace Word,
        m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
          (inferInstance : TopologicalSpace Word) ∧
        (∀ x y : Word, @dist Word m.toDist x y = wordDistance x y) ∧
        letI : MetricSpace Word := m
        let Z := ClosedWords (shifts w)
        Nonempty Z ∧ CompactSpace Z ∧
        ∃ S : Z → Z, (∀ x : Z, leftShift x.val = (S x).val) ∧
          Continuous S ∧ LocalUniformity.HasZeroOrbitBallEntropy S ∧
          Continuous (fun x : Z => (x.val 0 : ℂ))

end Spec
end OrdinaryV89.ConcatEntropy

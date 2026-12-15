import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CubesDefs
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.CubeData
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open LocalUniformity (CubeVertex ShortInterval)
open LocalUniformity.CubeSpec (position cornerProduct intervalCubes intervalGowers)
open scoped BigOperators

namespace OrdinaryV89.CubeIntervalsSpec

/-- Change the base of a cube by an integer, preserving all steps. -/
abbrev translate := LocalUniformity.CubeDataSpec.translate

def translateType := (s : ℕ) → ℤ → (CubeTuple s ↪ CubeTuple s)

def integerCountStatement : Prop :=
  ∀ (x H : ℝ), 0 ≤ H →
    (((ShortInterval.mk x H).integers.card : ℕ) : ℤ) = ⌊x + H⌋ - ⌊x⌋

def translateCubesStatement : Prop :=
  ∀ (s : ℕ) (I : ShortInterval),
    (cubes s I.integers.card).map (translate s (⌊I.v⌋ + 1)) = intervalCubes s I

def translateVertexStatement : Prop :=
  ∀ (s : ℕ) (a : ℤ) (c : CubeTuple s) (ω : CubeVertex s),
    position ((translate s a) c).1 ((translate s a) c).2 ω =
      a + position c.1 c.2 ω

def translateCornerProductStatement : Prop :=
  ∀ (s : ℕ) (a : ℤ) (c : CubeTuple s) (f : CubeVertex s → ℤ → ℂ),
    cornerProduct f ((translate s a) c).1 ((translate s a) c).2 =
      cornerProduct (fun ω i => f ω (a + i)) c.1 c.2

def cubeCountStatement : Prop :=
  ∀ (s : ℕ) (I : ShortInterval),
    (intervalCubes s I).card = (cubes s I.integers.card).card

def translateGowersStatement : Prop :=
  ∀ (s : ℕ) (I : ShortInterval) (f : IntegerSequence),
    intervalGowers s I f =
      blockGowers s I.integers.card (fun i => f (⌊I.v⌋ + 1 + i))

def unitCellStatement : Prop :=
  ∀ (s m : ℕ) (b : ArithmeticSequence) (n : ℕ) (x : ℝ),
    0 < n → (n : ℝ) - 1 ≤ x → x < (n : ℝ) →
      intervalGowers s ⟨x, m⟩ (zeroExtend b) = A s m b n

def intervalIntegrableStatement : Prop :=
  ∀ (s m : ℕ) (b : ArithmeticSequence), 2 ≤ s → OneBounded b →
    ∀ a c : ℝ, IntervalIntegrable (fun x : ℝ => intervalGowers s ⟨x, m⟩ (zeroExtend b))
      MeasureTheory.volume a c

def integerIntegralStatement : Prop :=
  ∀ (s m : ℕ) (b : ArithmeticSequence), 2 ≤ s → 0 < m → OneBounded b →
    ∀ K : ℕ, 0 < K →
      (∫ x in (K : ℝ)..(2 * (K : ℝ)), intervalGowers s ⟨x, m⟩ (zeroExtend b)) =
        ∑ n ∈ Finset.Ioc K (2 * K), A s m b n

def realIntegralStatement : Prop :=
  ∀ (s m : ℕ) (b : ArithmeticSequence), 2 ≤ s → 0 < m → OneBounded b →
    ∀ X : ℝ, 1 ≤ X →
      |(∫ x in X..(2 * X), intervalGowers s ⟨x, m⟩ (zeroExtend b)) -
          ∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊, A s m b n| ≤ 2

end OrdinaryV89.CubeIntervalsSpec

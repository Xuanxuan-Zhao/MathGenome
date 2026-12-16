import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CubeIntervals
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ShortCube
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.RealCube

open LocalUniformity (AdaptedIntegralBasis CubeVertex FilteredNilmanifold NilpotentLieGroup
  ShortInterval finiteAverage)
open LocalUniformity.AtomSpec (IsFixedObservable localUniformity)
open LocalUniformity.CubeSpec (conjugateAt cornerProduct intervalCubes intervalGowers position)
open LocalUniformity.CubesSpec (integerCentreMean)
open OrdinaryV89 (A ArithmeticSequence CubeTuple IntegerSequence OneBounded blockGowers cubes
  zeroExtend)
open OrdinaryV89.CubeIntervalsSpec (translate)
open OrdinaryV89.ShortCubeSpec (fullCubeMean)
open scoped BigOperators

namespace ShiftLimits.CubeWindowsSpec

/-- In the paper's zero-based convention the change of base is by one plus the floor. -/
def translateWindowStatement : Prop :=
  ∀ (s : ℕ) (x H : ℝ), 0 ≤ H →
    let I : ShortInterval := ⟨x, H⟩
    let m := (⌊x + H⌋ - ⌊x⌋).toNat
    let a : ℤ := ⌊x⌋ + 1
    (cubes s m).map (translate s a) = intervalCubes s I ∧
    (intervalCubes s I).card = (cubes s m).card ∧
    (∀ (c : CubeTuple s) (ω : CubeVertex s),
      (translate s a c).2 = c.2 ∧
      position (translate s a c).1 (translate s a c).2 ω = a + position c.1 c.2 ω) ∧
    (∀ (c : CubeTuple s) (f : CubeVertex s → ℤ → ℂ),
      cornerProduct f (translate s a c).1 (translate s a c).2 =
        cornerProduct (fun ω i => f ω (a + i)) c.1 c.2) ∧
    ∀ f : IntegerSequence, intervalGowers s I f = blockGowers s m (fun i => f (a + i))

def unitCellStatement : Prop :=
  ∀ (s m : ℕ) (b : ArithmeticSequence) (n : ℕ) (x : ℝ),
    2 ≤ s → 1 ≤ m → OneBounded b → 1 ≤ n → (n : ℝ) - 1 ≤ x → x < (n : ℝ) →
      intervalGowers s ⟨x, m⟩ (zeroExtend b) = A s m b n

def integerIntegralStatement : Prop :=
  ∀ (s m : ℕ) (b : ArithmeticSequence), 2 ≤ s → 1 ≤ m → OneBounded b →
    ∀ K : ℕ, 1 ≤ K →
      (∫ x in Set.Icc (K : ℝ) (2 * (K : ℝ)), intervalGowers s ⟨x, m⟩ (zeroExtend b)) =
        ∑ n ∈ Finset.Ioc K (2 * K), A s m b n

def realIntegralStatement : Prop :=
  ∀ (s m : ℕ) (b : ArithmeticSequence), 2 ≤ s → 1 ≤ m → OneBounded b →
    ∀ X : ℝ, 1 ≤ X →
      |(∫ x in Set.Icc X (2 * X), intervalGowers s ⟨x, m⟩ (zeroExtend b)) -
          ∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊, A s m b n| ≤ 2

/-- The cube mean in (fullcube), with positive integer offsets and centres. -/
def fullCubeMeanFormulaStatement : Prop :=
  ∀ (j H : ℕ) (g : ArithmeticSequence) (X : ℝ), 0 ≤ X →
    fullCubeMean j H g X =
      finiteAverage (LocalUniformity.CubeDataSpec.cubes j H) (fun c =>
        (∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊,
          ∏ ω : CubeVertex j, conjugateAt ω (g (n + (position c.1 c.2 ω).toNat))) /
          (X : ℂ))

def integerCentreMeanEqStatement : Prop :=
  ∀ (j H : ℕ) (g : ArithmeticSequence) (X : ℝ), 0 ≤ X →
    integerCentreMean j g X H = (fullCubeMean j H g X).re

def fullCubeLowerBoundStatement.{u, v} : Prop :=
  ∀ {N : NilpotentLieGroup.{u, v}} {k d : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d) (F : M.Quotient → ℂ),
    IsFixedObservable B F →
    ∀ (η : ℝ), 0 < η → ∀ (j : ℕ), k + 1 ≤ j →
      ∃ (δ X₀ : ℝ), 0 < δ ∧ 1 ≤ X₀ ∧
        ∀ (g : ArithmeticSequence) (X : ℝ) (H : ℕ),
          OneBounded g → X₀ ≤ X → 2 ≤ H → (H : ℝ) ≤ X →
          η * X * (H : ℝ) ≤ localUniformity F g X H →
          δ ≤ (fullCubeMean j H g X).re

def positiveIntegerCentresStatement.{u, v} : Prop :=
  ∀ {N : NilpotentLieGroup.{u, v}} {k d : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d) (F : M.Quotient → ℂ), IsFixedObservable B F →
    ∀ (η : ℝ), 0 < η →
      ∃ (δ X₀ H₀ : ℝ), 0 < δ ∧ 1 ≤ X₀ ∧ 2 ≤ H₀ ∧
        ∀ (g : ArithmeticSequence) (X H : ℝ),
          OneBounded g → X₀ ≤ X → H₀ ≤ H → H ≤ X →
          η * X * H ≤ localUniformity F g X H →
          ∃ L : ℕ, (L = ⌊H⌋₊ ∨ (0 < Int.fract H ∧ L = ⌈H⌉₊)) ∧
            |(L : ℝ) - H| ≤ 1 ∧ δ ≤ (fullCubeMean (k + 1) L g X).re

end ShiftLimits.CubeWindowsSpec

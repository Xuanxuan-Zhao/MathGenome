import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Fixed
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Dual
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.CubeData
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

namespace LocalUniformity.CubesSpec

noncomputable section

open MeasureTheory

/-- The moment on the original real windows, normalized by the length of the centre range. -/
def meanMoment (j : ℕ) (g : ArithmeticSequence) (X H : ℝ) : ℝ :=
  (∫ x in Set.Icc X (2 * X),
    CubeSpec.intervalGowers j ⟨x, H⟩ (zeroExtend g) ^ (2 ^ j : ℕ)) / X

/-- The uniform cube average with its integer centres in the original dyadic interval. -/
def integerCentreMean (j : ℕ) (g : ArithmeticSequence) (X : ℝ) (N : ℕ) : ℝ :=
  (finiteAverage (CubeDataSpec.cubes j N) (fun c =>
    (∑ n ∈ (ShortInterval.mk X X).integers,
      CubeSpec.cornerProduct (fun _ a => zeroExtend g (n + a)) c.1 c.2) / (X : ℂ))).re

/-- The two integer lengths, with weights given by the fractional part of H.
The two end regions in the centre integral contribute at most 2/X. -/
def fractionalEndpointsStatement : Prop :=
  ∀ (j : ℕ) (g : ArithmeticSequence) (X H : ℝ), 0 < j → OneBounded g →
    1 ≤ X → 0 ≤ H →
    |meanMoment j g X H -
      ((1 - Int.fract H) * integerCentreMean j g X ⌊H⌋₊ +
        Int.fract H * integerCentreMean j g X (⌊H⌋₊ + 1))| ≤ 2 / X

/-- Bias of the original multiplicative function forces a positive cube moment
for the model of the original maximizing pair, at order k+1. -/
def positiveMomentStatement.{u,v} : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k dim : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M dim) (F : M.Quotient → ℂ),
    AtomSpec.IsFixedObservable B F →
    ∀ η : ℝ, 0 < η →
      ∃ δ X₀ H₀ : ℝ, 0 < δ ∧
        ∀ (X H : ℝ) (f : ArithmeticSequence) (a : ModelPair),
          X₀ ≤ X → H₀ ≤ H → ShortAdmissible X H →
          OneBounded f → CoprimeMultiplicative f → ModelSpec.IsChoice f X a →
          η * X * H ≤ AtomSpec.localUniformity F f X H →
          δ ≤ meanMoment (k + 1) (ModelSpec.model f X a) X H

/-- One of the two integer lengths retains positive bias after averaging the
same model's cube products over the original dyadic integer centres. -/
def positiveIntegerCentresStatement.{u,v} : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k dim : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M dim) (F : M.Quotient → ℂ),
    AtomSpec.IsFixedObservable B F →
    ∀ η : ℝ, 0 < η →
      ∃ δ X₀ H₀ : ℝ, 0 < δ ∧
        ∀ (X H : ℝ) (f : ArithmeticSequence) (a : ModelPair),
          X₀ ≤ X → H₀ ≤ H → ShortAdmissible X H →
          OneBounded f → CoprimeMultiplicative f → ModelSpec.IsChoice f X a →
          η * X * H ≤ AtomSpec.localUniformity F f X H →
          ∃ L : ℕ, (L = ⌊H⌋₊ ∨ (0 < Int.fract H ∧ L = ⌊H⌋₊ + 1)) ∧
            |(L : ℝ) - H| ≤ 1 ∧
            δ ≤ integerCentreMean (k + 1) (ModelSpec.model f X a) X L

end

end LocalUniformity.CubesSpec

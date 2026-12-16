import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineOpenCube

open scoped BigOperators

namespace ShiftLimits.Coding.OpenCubeSpec

open OrdinaryV89
open OrdinaryV89.AffineConvolutionsSpec (oddPart reverseCoefficient unitPhase)

/-- Modulation of the letters of a local word by its linear parity phase. -/
def parityModulationStatement : Prop :=
  ∀ (s m n : ℕ), 2 ≤ s → 0 < m → 0 < n →
    ∀ b : ArithmeticSequence, OneBounded b →
      blockGowers s m (fun i => (-1 : ℂ) ^ i * zeroExtend b ((n : ℤ) + i)) =
        A s m b n

/-- Restricting the sequence to odd arguments contracts the local norm. -/
def oddPartStatement : Prop :=
  ∀ (s m n : ℕ), 2 ≤ s → 0 < m → 0 < n →
    ∀ b : ArithmeticSequence, OneBounded b →
      A s m (oddPart b) n ≤ A s m b n

/-- The complete quotient row is estimated using the short words at its
consecutive length-`m` block starts, as in (openg). -/
def openRowStatement : Prop :=
  ∀ (s : ℕ), 2 ≤ s → ∃ C : ℝ, 0 < C ∧
    ∀ (D m n d : ℕ), 0 < D → 0 < m → 0 < n → 0 < d → d ≤ D →
    ∀ b : ArithmeticSequence, OneBounded b →
      let M := D.factorial * m
      let a := (n + (d - 1)) / d
      A s (M / d) (oddPart b) a ^ (2 ^ s : ℕ) ≤
        C * (((m : ℝ) * (d : ℝ)) / (M : ℝ) *
          ∑ j ∈ Finset.range (M / (m * d)), A s m b (a + j * m))

/-- The phase cube estimate after opening the reverse convolution at the base
vertex, with the finite absolute divisor tail from (openv). -/
def openCubeStatement : Prop :=
  ∀ (s : ℕ), 2 ≤ s → ∃ C : ℝ, 0 < C ∧
    ∀ (D m n : ℕ), 0 < D → 0 < m → 0 < n →
    ∀ b : ArithmeticSequence, OneBounded b → Multiplicative b →
      let M := D.factorial * m
      let g := reverseCoefficient b
      A s M (unitPhase b) n ^ (2 ^ s : ℕ) ≤
        C * ((∑ d ∈ Finset.Icc 1 D, ‖g d‖ / (d : ℝ) *
              A s (M / d) (oddPart b) ((n + (d - 1)) / d)) +
          (1 / (M : ℝ)) * ∑ i ∈ Finset.range M,
            ∑ d ∈ (n + i).divisors.filter (D < ·), ‖g d‖)

end ShiftLimits.Coding.OpenCubeSpec

import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.FunctionSpaces.BesselData
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.FunctionSpaces.DyadicPieces
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Multipliers.Mihlin

/-! Bessel potentials and the inhomogeneous Triebel–Lizorkin square norm. -/

open MeasureTheory
open scoped ENNReal NNReal

namespace Specs.AN06.FunctionSpaces

open Specs.AN06.Fourier
open Specs.AN06.Multipliers.Mihlin (Exponent)

/-- The constants are independent of the tempered distribution and its representative. -/
def besselSquareNormEquivalenceType : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ (χ : DyadicCutoff d) (s : ℝ) (p : Exponent),
    letI : Fact (1 < p.val) := ⟨p.one_lt⟩
    letI : Fact (p.val < ∞) := ⟨p.lt_top⟩
    ∃ C : ℝ≥0, 1 ≤ C ∧ ∀ f : Tempered.Distribution d,
      (Tempered.HasLpRepresentative p.val (besselPotential s f) ↔
        TriebelLizorkin χ s p.val f) ∧
      ∀ g : Lp ℂ p.val (volume : Measure (Euclidean d)),
        Tempered.regularLp g = besselPotential s f →
        (C : ℝ≥0∞)⁻¹ * ‖g‖ₑ ≤ triebelLizorkinNorm χ s p.val f ∧
          triebelLizorkinNorm χ s p.val f ≤ (C : ℝ≥0∞) * ‖g‖ₑ

/-- At order zero the square norm characterizes the ordinary Lebesgue space. -/
def zeroOrderSquareNormEquivalenceType : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ (χ : DyadicCutoff d) (p : Exponent),
    letI : Fact (1 < p.val) := ⟨p.one_lt⟩
    letI : Fact (p.val < ∞) := ⟨p.lt_top⟩
    ∃ C : ℝ≥0, 1 ≤ C ∧ ∀ f : Tempered.Distribution d,
      (Tempered.HasLpRepresentative p.val f ↔ TriebelLizorkin χ 0 p.val f) ∧
      ∀ g : Lp ℂ p.val (volume : Measure (Euclidean d)), Tempered.regularLp g = f →
        (C : ℝ≥0∞)⁻¹ * ‖g‖ₑ ≤ triebelLizorkinNorm χ 0 p.val f ∧
          triebelLizorkinNorm χ 0 p.val f ≤ (C : ℝ≥0∞) * ‖g‖ₑ

end Specs.AN06.FunctionSpaces

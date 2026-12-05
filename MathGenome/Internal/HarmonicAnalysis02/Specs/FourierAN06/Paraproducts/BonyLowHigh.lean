import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.FunctionSpaces.DyadicPieces

open MeasureTheory
open scoped ENNReal NNReal

namespace Specs.FourierAN06.Paraproducts

open Specs.AN06.Fourier
open Specs.AN06.FunctionSpaces

noncomputable section

abbrev ComplexLp (d : ℕ) (p : ℝ≥0∞) :=
  Lp ℂ p (volume : Measure (Euclidean d))

/-- The term at high frequency index `n + 4`, with all low blocks through `n`. -/
def lowHighTerm {d : ℕ} (χ : DyadicCutoff d) {p₁ p₂ : ℝ≥0∞}
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)]
    (f : ComplexLp d p₁) (g : ComplexLp d p₂) (n : ℕ) (x : Euclidean d) : ℂ :=
  (∑ j ∈ Finset.range (n + 1), dyadicPieceFun χ j (Tempered.regularLp f) x) *
    dyadicPieceFun χ (n + 4) (Tempered.regularLp g) x

/-- The separated low–high contribution in AN06-C06-11. The series is
summed in the norm of the target space over finite sets of scale indices. -/
def bonyLowHighType : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (χ : DyadicCutoff d) (p₁ p₂ r : ℝ≥0∞),
    ∀ (_hp₁ : 1 < p₁), p₁ < ∞ → ∀ (_hp₂ : 1 < p₂), p₂ < ∞ →
    ∀ (_hr : 1 < r), r < ∞ →
    r⁻¹ = p₁⁻¹ + p₂⁻¹ →
    letI : Fact (1 ≤ p₁) := ⟨_hp₁.le⟩
    letI : Fact (1 ≤ p₂) := ⟨_hp₂.le⟩
    letI : Fact (1 ≤ r) := ⟨_hr.le⟩
    ∃ C : ℝ≥0, ∀ (f : ComplexLp d p₁) (g : ComplexLp d p₂),
      ∃ (terms : ℕ → ComplexLp d r) (u : ComplexLp d r),
        (∀ n, (terms n : Euclidean d → ℂ) =ᵐ[volume] lowHighTerm χ f g n) ∧
        HasSum terms u ∧
        (∀ s : Finset ℕ, ‖∑ n ∈ s, terms n‖ ≤ C * ‖f‖ * ‖g‖) ∧
        ‖u‖ ≤ C * ‖f‖ * ‖g‖

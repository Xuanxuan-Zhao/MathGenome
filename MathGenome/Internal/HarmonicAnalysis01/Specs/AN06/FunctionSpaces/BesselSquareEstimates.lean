import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.FunctionSpaces.BesselSignedSymbols
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Multipliers.Mihlin

/-! Square estimates for the two families of Bessel multipliers. -/

open MeasureTheory
open scoped ENNReal NNReal

namespace Specs.AN06.FunctionSpaces

open Specs.AN06.Fourier
open Specs.AN06.Multipliers.Mihlin (Exponent StrongOperator HasL2Symbol Agrees)

noncomputable section

def besselSquareType : Type :=
  ∀ {d : ℕ}, (ℕ → Euclidean d → ℂ) → Euclidean d → ℝ≥0∞

/-- The pointwise square function of the (already weighted) multiplier outputs. -/
def besselSquare : besselSquareType := fun {_d} u x =>
  (∑' j : ℕ, ‖u j x‖ₑ ^ (2 : ℕ)) ^ (1 / 2 : ℝ)

/-- A realization as the bounded extension of the canonical Plancherel multiplier,
with its tempered action and its Schwartz representative on Schwartz inputs. -/
def IsBesselSquareRealization {d : ℕ} (p : Exponent) (m : Euclidean d → ℂ)
    (R : StrongOperator d p) : Prop :=
  (∃ T : L2 d →L[ℂ] L2 d, HasL2Symbol T m ∧ Agrees T p R) ∧
  (∀ g : Lp ℂ p.val (volume : Measure (Euclidean d)),
    Tempered.regularLp (R g) = Tempered.multiplier m (Tempered.regularLp g)) ∧
  (∀ h : Schwartz d,
    R (h.toLp p.val volume) = (SchwartzMap.fourierMultiplierCLM ℂ m h).toLp p.val volume)

def besselSquareEstimatesType : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ (χ : DyadicCutoff d) (s : ℝ) (p : Exponent),
    ∃ (C : ℝ≥0) (M N : ℕ → StrongOperator d p), 0 < C ∧
      (∀ j, IsBesselSquareRealization p (besselDyadicSymbol χ s j) (M j) ∧
            IsBesselSquareRealization p (besselReproducingSymbol χ s j) (N j)) ∧
      ∀ g : Lp ℂ p.val (volume : Measure (Euclidean d)),
        eLpNorm (besselSquare fun j x => M j g x) p.val volume ≤ (C : ℝ≥0∞) * ‖g‖ₑ ∧
        eLpNorm (besselSquare fun j x => N j g x) p.val volume ≤ (C : ℝ≥0∞) * ‖g‖ₑ

end

end Specs.AN06.FunctionSpaces

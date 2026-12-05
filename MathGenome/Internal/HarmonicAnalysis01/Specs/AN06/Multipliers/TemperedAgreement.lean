import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Fourier.TemperedMultipliers
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Multipliers.MihlinData

/-! The distributional agreement used for the Laplacian resolvent and the
Bessel square-function estimates. -/

open MeasureTheory
open scoped ENNReal

namespace Specs.AN06.Multipliers.TemperedAgreement

open Specs.AN06.Fourier (Euclidean L2)
open Specs.AN06.Fourier.Tempered (multiplier regularLp)
open Specs.AN06.Multipliers.Mihlin (HasL2Symbol)

/-- A bounded smooth temperate symbol acts on (L^p) through the same tempered
multiplier as its bounded extension from the whole (L^2 \\cap L^p) intersection. -/
def agreementType : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)], 1 < p → p < ∞ →
    ∀ {m : Euclidean d → ℂ}, m.HasTemperateGrowth →
      (∃ B : ℝ, ∀ ξ, ‖m ξ‖ ≤ B) →
    ∀ {T : L2 d →L[ℂ] L2 d}, HasL2Symbol T m →
    ∀ {R : Lp ℂ p (volume : Measure (Euclidean d)) →L[ℂ] Lp ℂ p volume},
      (∀ (f : Euclidean d → ℂ) (hf : MemLp f p volume) (hf₂ : MemLp f 2 volume),
        (R (hf.toLp f) : Euclidean d → ℂ) =ᵐ[volume] (T (hf₂.toLp f) : Euclidean d → ℂ)) →
      ∀ f : Lp ℂ p (volume : Measure (Euclidean d)),
        regularLp (R f) = multiplier m (regularLp f)

end Specs.AN06.Multipliers.TemperedAgreement

import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Paraproducts.BonyLowHigh
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Paraproducts.BonyResonance

open MeasureTheory
open scoped ENNReal NNReal

namespace Specs.FourierAN06.Paraproducts

open Specs.AN06.Fourier
open Specs.AN06.FunctionSpaces
open Specs.AN06.Paraproducts (ResonantPair resonantTerm)
open P102.U2.CZLpData (Exponent)

/-- AN06-C06-11. The separated series are indexed by the predecessor scale
`n = j - 4`. By commutativity, the high–low term is the low–high term on
the exchanged inputs. All three series converge in the norm of `L^r`. -/
def bonyDecompositionType : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (χ : DyadicCutoff d) (p₁ p₂ r : Exponent),
    p₁.val⁻¹ + p₂.val⁻¹ = r.val⁻¹ →
    ∃ C : ℝ≥0, ∀ (f : ComplexLp d p₁.val) (g : ComplexLp d p₂.val),
      ∃ (lowHigh highLow : ℕ → ComplexLp d r.val)
        (resonance : ResonantPair → ComplexLp d r.val) (u v w : ComplexLp d r.val),
        (∀ n, (lowHigh n : Euclidean d → ℂ) =ᵐ[volume] lowHighTerm χ f g n) ∧
        (∀ n, (highLow n : Euclidean d → ℂ) =ᵐ[volume] lowHighTerm χ g f n) ∧
        (∀ jk, (resonance jk : Euclidean d → ℂ) =ᵐ[volume]
          resonantTerm χ (Tempered.regularLp f) (Tempered.regularLp g) jk) ∧
        HasSum lowHigh u ∧ HasSum highLow v ∧ HasSum resonance w ∧
        ((u + v + w : ComplexLp d r.val) : Euclidean d → ℂ) =ᵐ[volume]
          (fun x => f x * g x) ∧
        ‖u‖ ≤ C * ‖f‖ * ‖g‖ ∧ ‖v‖ ≤ C * ‖f‖ * ‖g‖ ∧ ‖w‖ ≤ C * ‖f‖ * ‖g‖

end Specs.FourierAN06.Paraproducts

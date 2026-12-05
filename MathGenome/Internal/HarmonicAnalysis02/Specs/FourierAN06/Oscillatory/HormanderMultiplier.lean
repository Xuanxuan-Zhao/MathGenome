import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Oscillatory.SobolevSymbolData
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.SingularIntegrals.ConvolutionData

/-! The Sobolev form of Hörmander's multiplier theorem (AN06-D03-12). -/

open MeasureTheory
open scoped ENNReal NNReal

namespace Specs.FourierAN06.Oscillatory.HormanderMultiplier

open Specs.AN06.Fourier (Euclidean)
open Specs.AN06.Multipliers.Mihlin (HasL2Symbol IsCutoff)
open Specs.AN06.SingularIntegrals
  (Agrees Compatible EndpointCompatible Exponent Extension Operator PairwiseCompatible
    StrongOperator WeakBound)
open SobolevSymbolData (symbolSobolevBoundValue)

noncomputable section

/-- The Plancherel action, weak endpoint, and all strong actions agree on their
full common domains. The constants may depend on the fixed cutoff. -/
def hormanderMultiplierType : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (s : ℝ), (d : ℝ) / 2 < s →
    ∀ (χ : Euclidean d → ℝ), IsCutoff χ →
      ∃ (C₁ : ℝ≥0) (C : Exponent → ℝ≥0),
        ∀ (m : Euclidean d → ℂ), MemLp m ∞ volume →
          symbolSobolevBoundValue χ m s < ⊤ →
          let A := (symbolSobolevBoundValue χ m s).toReal
          ∃ (T : Operator d) (S : Extension d) (R : ∀ p : Exponent, StrongOperator d p),
            HasL2Symbol T m ∧ Compatible T S ∧ WeakBound S ((C₁ : ℝ) * A) ∧
            (∀ p, ‖R p‖ ≤ (C p : ℝ) * A) ∧
            (∀ p, Agrees T p (R p)) ∧ PairwiseCompatible R ∧ EndpointCompatible S R

end

end Specs.FourierAN06.Oscillatory.HormanderMultiplier

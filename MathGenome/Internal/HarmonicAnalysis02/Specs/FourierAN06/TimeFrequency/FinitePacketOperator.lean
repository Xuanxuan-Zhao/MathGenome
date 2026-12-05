import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.TimeFrequency.Tiles

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false

namespace Specs.FourierAN06.TimeFrequency

/-- The uniform strong (L^p) bound (8.6) for the finite packet operator,
including absolute integrability of the coefficient pairings on its input domain. -/
def FinitePacketOperatorBound : Prop :=
  ∀ (φ : SchwartzMap ℝ ℂ), AdmissibleProfile φ →
    ∀ p : ℝ, 1 < p → ∃ C : ℝ, 0 < C ∧
      ∀ (P : Finset Tile) (N : ℝ → ℝ) (f : ℝ → ℂ),
        Measurable N → MemLp f (ENNReal.ofReal p) volume →
          (∀ R ∈ P, Integrable (fun y => f y * (starRingEnd ℂ) (packet φ R y)) volume) ∧
          MemLp (packetOutput P N φ f) (ENNReal.ofReal p) volume ∧
          eLpNorm (packetOutput P N φ f) (ENNReal.ofReal p) volume ≤
            ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume

end Specs.FourierAN06.TimeFrequency

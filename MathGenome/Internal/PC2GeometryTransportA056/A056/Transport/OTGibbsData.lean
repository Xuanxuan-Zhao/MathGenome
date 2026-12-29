import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTGibbsData

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace A056.OT.OTGibbsData

variable {d : ℕ}

abbrev gibbsMass (V : E d → ℝ) := A056.OT.gibbsMass V

abbrev gibbsLaw (V : E d → ℝ) (h₀ : 0 < gibbsMass V) (hfin : gibbsMass V < ∞) :=
  A056.OT.gibbsLaw V h₀ hfin

abbrev PositiveC1Density (μ : ProbabilityMeasure (E d)) (ρ : E d → ℝ) :=
  A056.OT.PositiveC1Density μ ρ

abbrev relativeFisher (V : E d → ℝ) (μ : ProbabilityMeasure (E d)) (ρ : E d → ℝ)
    (hV : ContDiff ℝ 1 V) (hρ : PositiveC1Density μ ρ) :=
  A056.OT.relativeFisher V μ ρ hV hρ

abbrev relativeFisherReal (V : E d → ℝ) (μ : ProbabilityMeasure (E d)) (ρ : E d → ℝ)
    (hV : ContDiff ℝ 1 V) (hρ : PositiveC1Density μ ρ)
    (hfin : relativeFisher V μ ρ hV hρ < ∞) :=
  A056.OT.relativeFisherReal V μ ρ hV hρ hfin

end A056.OT.OTGibbsData

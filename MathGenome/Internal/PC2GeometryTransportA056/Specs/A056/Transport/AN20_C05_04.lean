import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTWpData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTPaths

open MeasureTheory A056.Transport
open scoped unitInterval
noncomputable section
namespace A056.OT.Spec

def twoAtomLaw (t : I) : Measure ℝ :=
  ENNReal.ofReal (1 - (t : ℝ)) • Measure.dirac 0 +
  ENNReal.ofReal (t : ℝ) • Measure.dirac 1

def twoAtomGeodesic : Prop :=
  ∃ μ : I → Pp ℝ 1 le_rfl,
    (∀ t, (μ t).law.toMeasure = twoAtomLaw t) ∧
    ∀ s t, Wp (μ s) (μ t) = |(t : ℝ) - (s : ℝ)|

def twoAtomNoRepresentation : Prop :=
  letI : MeasurableSpace (Geo ℝ) := borel _
  ¬ ∃ η : ProbabilityMeasure (Geo ℝ),
    ∀ t : I, η.toMeasure.map (Geo.eval t) = twoAtomLaw t

end A056.OT.Spec

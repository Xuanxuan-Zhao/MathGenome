import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTPaths
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTEntropy
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTInterpolation
import Mathlib.MeasureTheory.Measure.OpenPos

open MeasureTheory
namespace A056.OT
universe u

/-- AN-20, Definition 3.4.2. Full support means positive mass on
every nonempty open set. Compactness makes P₂ cover all probabilities. -/
def WeakCDInfinity {X : Type u} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (K : ℝ) (m : ProbabilityMeasure X) : Prop :=
  Transport.IsGeodesicSpace X ∧ (m : Measure X).IsOpenPosMeasure ∧
  ∀ μ ν : Pp X 2 (by norm_num),
    (⊥ < relativeEntropy μ.law m ∧ relativeEntropy μ.law m < ⊤) →
    (⊥ < relativeEntropy ν.law m ∧ relativeEntropy ν.law m < ⊤) →
    ∃ γ : unitInterval → Pp X 2 (by norm_num), IsWpGeodesicFrom μ ν γ ∧
      ∀ t : unitInterval, relativeEntropy (γ t).law m ≤
        ((1 - (t : ℝ) : ℝ) : EReal) * relativeEntropy μ.law m +
        ((t : ℝ) : EReal) * relativeEntropy ν.law m -
        ((K / 2 * (t : ℝ) * (1 - (t : ℝ)) * Wp μ ν ^ 2 : ℝ) : EReal)

namespace CDSpec

def conditionType := ∀ {X : Type u} [MetricSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X], ℝ → ProbabilityMeasure X → Prop

def compactMoment : Prop :=
  ∀ {X : Type u} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : ProbabilityMeasure X), HasFiniteMoment 2 μ

def singularEntropy : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (μ m : ProbabilityMeasure X),
    ¬ (μ : Measure X) ≪ (m : Measure X) → relativeEntropy μ m = ⊤

end CDSpec
end A056.OT

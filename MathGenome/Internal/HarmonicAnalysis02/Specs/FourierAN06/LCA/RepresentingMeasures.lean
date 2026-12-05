import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.LCA.FourierData
import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec

/-! Bounded complex densities and the cross-density identity for representing measures. -/

noncomputable section

open MeasureTheory

namespace Specs.FourierAN06.LCA

universe u

abbrev ComplexDensityType :=
  ∀ {X : Type u} [MeasurableSpace X], ComplexMeasure X → (X → ℂ) → ComplexMeasure X

/-- The mass of a measurable set is the integral of the weight on that set,
using complex multiplication as the pairing. -/
def complexDensityValue : ComplexDensityType.{u} :=
  fun ν w => ν.withDensity w (ContinuousLinearMap.mul ℝ ℂ)

def complexDensityOfMeasureProp : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (m : Measure X) [IsFiniteMeasure m]
    (w : X → ℂ), Integrable w m →
      complexDensityValue (measureToComplexValue m) w = m.withDensityᵥ w

def complexDensityWithDensityProp : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (m : Measure X) (g w : X → ℂ),
    Integrable g m → Measurable w → (∃ C : ℝ, ∀ x, ‖w x‖ ≤ C) →
      complexDensityValue (m.withDensityᵥ g) w = m.withDensityᵥ (fun x => w x * g x)

def representingMeasuresProp : Prop :=
  ∀ {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (νb νc : @ComplexMeasure (PontryaginDual G) (dualBorelValue G)),
    isComplexRadonValue νb → isComplexRadonValue νc →
    Integrable (inverseComplexValue νb) μ → Integrable (inverseComplexValue νc) μ →
    @complexDensityValue (PontryaginDual G) (dualBorelValue G) νc
      (fourierIntegralValue μ (inverseComplexValue νb)) =
    @complexDensityValue (PontryaginDual G) (dualBorelValue G) νb
      (fourierIntegralValue μ (inverseComplexValue νc))

end Specs.FourierAN06.LCA

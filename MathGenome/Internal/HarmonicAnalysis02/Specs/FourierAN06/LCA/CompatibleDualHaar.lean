import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.LCA.ConvolutionSquares

/-! Compatible dual Haar measure and initial inversion. -/

open MeasureTheory
open scoped CompactlySupported

namespace Specs.FourierAN06.LCA

universe u

attribute [local instance] dualBorelValue

/-- The unique regular Haar measure on the dual with the Fourier–Stieltjes
inversion property for integrable inverse transforms. -/
def existsUniqueCompatibleDualHaarProp : Prop :=
  ∀ {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular],
    ∃! m : Measure (PontryaginDual G), isCompatibleDualHaarValue μ m

/-- Initial inversion applies to every pointwise convolution square, with
its finite positive Radon representative. -/
def convolutionSquareInitialInversionProp : Prop :=
  ∀ {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (m : Measure (PontryaginDual G)), isCompatibleDualHaarValue μ m →
    ∀ h : C_c(G, ℂ), let c := convolutionSquareValue μ h
      Integrable c μ ∧
        ∃ ν : Measure (PontryaginDual G), ∃ _ : IsFiniteMeasure ν,
          ν.Regular ∧ c = inversePositiveValue ν ∧
            Integrable (fourierIntegralValue μ c) m ∧
              measureToComplexValue ν = m.withDensityᵥ (fourierIntegralValue μ c)

end Specs.FourierAN06.LCA

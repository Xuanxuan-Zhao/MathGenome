import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.LCA.PositiveConvolution

/-! The uniform Fourier estimate for the positive functional in Bochner's theorem. -/

open MeasureTheory

namespace Specs.FourierAN06.LCA

open _root_.Specs.ExpandedFA.BanachAlgebra.GroupAlgebraCharacters (L1)

universe u

/-- The functional defined by a continuous positive-definite function is bounded
by its identity value times the uniform norm of the Fourier transform. -/
def positiveFunctionalFourierBoundProp : Prop :=
  ∀ {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (b : G → ℂ), Continuous b → isPositiveDefiniteValue b → ∀ f : L1 μ,
      ‖positiveFunctionalValue μ b f‖ ≤ (b 1).re * ⨆ χ : PontryaginDual G, ‖fourierValue μ f χ‖

end Specs.FourierAN06.LCA

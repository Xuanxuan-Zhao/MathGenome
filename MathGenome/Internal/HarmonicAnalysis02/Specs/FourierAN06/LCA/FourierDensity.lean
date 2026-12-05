import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.LCA.FourierData
import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.Topology.ContinuousMap.ZeroAtInfty

/-! The (C₀) Fourier transform and uniform Fourier density on the dual of an LCA group. -/

open MeasureTheory Set
open scoped CompactlySupported ZeroAtInfty

namespace Specs.FourierAN06.LCA

universe u

/-- The Fourier transform of each integrable class is continuous and vanishes at infinity. -/
def fourierMemC0Prop : Prop :=
  ∀ {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] (f : G →₁[μ] ℂ),
    ∃ F : C₀(PontryaginDual G, ℂ), (F : PontryaginDual G → ℂ) = fourierValue μ f

/-- The (L¹) Fourier transforms are dense for the uniform norm. -/
def fourierDenseProp : Prop :=
  ∀ {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular],
    Dense {F : C₀(PontryaginDual G, ℂ) |
      ∃ f : G →₁[μ] ℂ, (F : PontryaginDual G → ℂ) = fourierValue μ f}

/-- The Fourier transforms of compactly supported continuous functions are
already dense for the uniform norm. -/
def fourierCompactDenseProp : Prop :=
  ∀ {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular],
    Dense {F : C₀(PontryaginDual G, ℂ) |
      ∃ f : C_c(G, ℂ), (F : PontryaginDual G → ℂ) = fourierIntegralValue μ f}

end Specs.FourierAN06.LCA

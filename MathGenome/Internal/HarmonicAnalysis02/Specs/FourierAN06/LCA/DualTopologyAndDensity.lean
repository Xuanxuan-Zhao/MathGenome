import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.LCA.CharacterTopology
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.LCA.FourierDensity

/-! Dual topology, Fourier density, and uniqueness of finite complex Radon measures. -/

open MeasureTheory
open scoped ZeroAtInfty

namespace Specs.FourierAN06.LCA

universe u

/-- The Fourier–Stieltjes transform is injective on finite complex Radon measures. -/
def inverseComplexInjectiveOnRadon (G : Type u) [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] : Prop :=
  Set.InjOn (inverseComplexValue (G := G)) {ν | isComplexRadonValue ν}

/-- The uniqueness conclusion for a group equipped with regular Haar measure. -/
def inverseComplexInjectiveProp : Prop :=
  ∀ {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular],
    inverseComplexInjectiveOnRadon G

/-- The compact-open dual, its weak-* character model, uniform density of Fourier
transforms in C₀, and uniqueness of Fourier–Stieltjes transforms. -/
def dualTopologyAndDensityProp : Prop :=
  ∀ {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular],
    LocallyCompactSpace (PontryaginDual G) ∧ T2Space (PontryaginDual G) ∧
    IsTopologicalGroup (PontryaginDual G) ∧
    (∃ e : PontryaginDual G ≃ₜ ↥(convolutionCharacterSetValue μ),
      ∀ χ f, (e χ).val f = fourierValue μ f χ) ∧
    (∀ f : G →₁[μ] ℂ, ∃ F : C₀(PontryaginDual G, ℂ),
      (F : PontryaginDual G → ℂ) = fourierValue μ f) ∧
    Dense {F : C₀(PontryaginDual G, ℂ) |
      ∃ f : G →₁[μ] ℂ, (F : PontryaginDual G → ℂ) = fourierValue μ f} ∧
    inverseComplexInjectiveOnRadon G

end Specs.FourierAN06.LCA

import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.LCA.FourierData

/-! Absolute Fourier inversion for arbitrary locally compact Hausdorff abelian groups. -/

open MeasureTheory

namespace Specs.FourierAN06.LCA

universe u

attribute [local instance] dualBorelValue

/-- If both a function and its Fourier transform are integrable for the
compatible Haar measures, the inverse integral is continuous and agrees
almost everywhere with the original function. -/
def absoluteInversionProp : Prop :=
  ∀ {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (m : Measure (PontryaginDual G)), isCompatibleDualHaarValue μ m →
    ∀ f : G → ℂ, Integrable f μ → Integrable (fourierIntegralValue μ f) m →
      let g := fun x : G => ∫ χ, fourierIntegralValue μ f χ * characterEvalValue x χ ∂m
      Continuous g ∧ f =ᵐ[μ] g

end Specs.FourierAN06.LCA

import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.LCA.PlancherelIsometry

/-! Plancherel and absolute Fourier inversion for locally compact abelian groups. -/

open MeasureTheory

namespace Specs.FourierAN06.LCA

universe u

attribute [local instance] dualBorelValue

/-- The integral Fourier transform extends uniquely to a unitary on `L²`.
When a function and its transform are integrable, the inverse integral
is a continuous representative of the function. -/
def plancherelAndInversionProp : Prop :=
  ∀ {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (m : Measure (PontryaginDual G)), isCompatibleDualHaarValue μ m →
    (∃! T : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 m,
      agreesWithFourierIntegral μ m T.toLinearIsometry) ∧
    (∀ f : G → ℂ, Integrable f μ → Integrable (fourierIntegralValue μ f) m →
      let g := fun x : G => ∫ χ, fourierIntegralValue μ f χ * characterEvalValue x χ ∂m
      Continuous g ∧ f =ᵐ[μ] g)

end Specs.FourierAN06.LCA

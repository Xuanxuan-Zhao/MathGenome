import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.ElementaryFactorPlancherel
import Mathlib.MeasureTheory.Constructions.Pi

/-! The product Plancherel unitary of AN-06, Theorem 4.4, in the
elementary parameters for the compact-open dual. -/

open MeasureTheory
open scoped ComplexConjugate

namespace Specs.AN06.Groups

universe u

/-- The Fourier integral against the product of the elementary characters. -/
noncomputable def elementaryProductFourierIntegral {ι : Type u} [Fintype ι]
    (m : ι → ElementaryFactor) (f : (∀ i, (m i).Carrier) → ℂ)
    (t : ∀ i, (m i).dual.Carrier) : ℂ :=
  ∫ x, f x * ∏ i, conj ((m i).character (t i) (x i) : ℂ)
    ∂(Measure.pi fun i => (m i).primalMeasure)

/-- The product Fourier integral on the entire intersection of L¹ and L²
agrees almost everywhere with a surjective complex-linear isometry on L². -/
def elementaryProductPlancherelProp : Prop :=
  ∀ {ι : Type u} [Fintype ι] (m : ι → ElementaryFactor),
    let μ := Measure.pi fun i => (m i).primalMeasure
    let ν := Measure.pi fun i => (m i).dualMeasure
    ∃ U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 ν,
      ∀ (f : (∀ i, (m i).Carrier) → ℂ) (hf : MemLp f 2 μ),
        Integrable f μ →
        (U (hf.toLp f) : (∀ i, (m i).dual.Carrier) → ℂ) =ᵐ[ν]
          elementaryProductFourierIntegral m f

end Specs.AN06.Groups

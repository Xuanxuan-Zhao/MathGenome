import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.TensorPlancherel

/-! Product Fourier inversion with the normalized elementary measures of
AN-06, Theorem 4.4. Frequencies are the parameters of the compact-open dual
from the elementary product duality specification. -/

open MeasureTheory

namespace Specs.AN06.Groups

universe u

/-- The positive-phase inverse Fourier integral on the elementary product. -/
noncomputable def elementaryProductFourierInverseIntegral {ι : Type u} [Fintype ι]
    (m : ι → ElementaryFactor) (g : (∀ i, (m i).dual.Carrier) → ℂ)
    (x : ∀ i, (m i).Carrier) : ℂ :=
  ∫ t, g t * ∏ i, ((m i).character (t i) (x i) : ℂ)
    ∂(Measure.pi fun i => (m i).dualMeasure)

def elementaryProductFourierInverseIntegralType :=
  ∀ {ι : Type u} [Fintype ι] (m : ι → ElementaryFactor),
    ((∀ i, (m i).dual.Carrier) → ℂ) → (∀ i, (m i).Carrier) → ℂ

/-- Agreement with the actual Fourier integral on the whole common domain. -/
def ElementaryProductFourierExtends {ι : Type u} [Fintype ι] (m : ι → ElementaryFactor)
    (U : Lp ℂ 2 (Measure.pi fun i => (m i).primalMeasure) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (Measure.pi fun i => (m i).dualMeasure)) : Prop :=
  let μ := Measure.pi fun i => (m i).primalMeasure
  let ν := Measure.pi fun i => (m i).dualMeasure
  ∀ (f : (∀ i, (m i).Carrier) → ℂ) (hf : MemLp f 2 μ), Integrable f μ →
    (U (hf.toLp f) : (∀ i, (m i).dual.Carrier) → ℂ) =ᵐ[ν]
      elementaryProductFourierIntegral m f

/-- The unitary extension is unique, its unitary inverse acts on all of L²,
and an integrable transform gives the unique continuous representative
by the inverse Fourier integral. -/
def elementaryProductFourierInversionProp : Prop :=
  ∀ {ι : Type u} [Fintype ι] (m : ι → ElementaryFactor),
    let μ := Measure.pi fun i => (m i).primalMeasure
    let ν := Measure.pi fun i => (m i).dualMeasure
    ∃ U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 ν,
      ElementaryProductFourierExtends m U ∧
      (∀ V, ElementaryProductFourierExtends m V → V = U) ∧
      (∀ f : Lp ℂ 2 μ, U.symm (U f) = f) ∧
      (∀ g : Lp ℂ 2 ν, U (U.symm g) = g) ∧
      ∀ (f : (∀ i, (m i).Carrier) → ℂ) (hf : MemLp f 2 μ), Integrable f μ →
        Integrable (elementaryProductFourierIntegral m f) ν →
        let F := elementaryProductFourierInverseIntegral m (elementaryProductFourierIntegral m f)
        Continuous F ∧
        (U.symm (U (hf.toLp f)) : (∀ i, (m i).Carrier) → ℂ) =ᵐ[μ] F ∧
        F =ᵐ[μ] f ∧
        ∀ G : (∀ i, (m i).Carrier) → ℂ, Continuous G → G =ᵐ[μ] f → G = F

end Specs.AN06.Groups

import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.RectifiableOps
import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch03.PrimitivePeriodCriterion

open D12Complex D12Complex.Stieltjes
open Specs.D12Complex.Ch03.PrimitivePeriodCriterion
namespace Specs.FourVolumeAnalysis.AN04.C01_02

/-- AN04-C01-02. The same mesh integral is used in both the period test
and the endpoint formula. IsPrimitive_value requires holomorphicity and
the pointwise equality of the complex derivative with f. -/
def contourIntegralsAndPrimitives_type : Prop :=
  RectifiableOps.meshIntegral_type ∧
  RectifiableOps.piecewiseFormula_type ∧
  RectifiableOps.reversal_type ∧
  RectifiableOps.concatenation_type ∧
  ∀ (Ω : Set ℂ) (f : ℂ → ℂ), IsDomain Ω → ContinuousOn f Ω →
    ((∃ F, IsPrimitive_value Ω f F) ↔
      ∀ γ : PiecewiseC1Path, γ.trace ⊆ Ω → γ.IsClosed → contourIntegral γ.path f = 0) ∧
    (∀ F, IsPrimitive_value Ω f F → ∀ γ : ComplexPath, Rectifiable γ → γ.trace ⊆ Ω →
      contourIntegral γ f = F γ.target - F γ.source)

end Specs.FourVolumeAnalysis.AN04.C01_02

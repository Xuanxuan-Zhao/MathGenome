import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.C01_02
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.RectifiableOps
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch03.PrimitivePeriodCriterion

open D12Complex D12Complex.Stieltjes
namespace FourVolumeAnalysis.AN04.C01_02

theorem contourIntegralsAndPrimitives :
    Specs.FourVolumeAnalysis.AN04.C01_02.contourIntegralsAndPrimitives_type := by
  refine ⟨RectifiableOps.meshIntegral, RectifiableOps.piecewiseFormula,
    RectifiableOps.reversal, RectifiableOps.concatenation, ?_⟩
  intro Ω f hΩ hf
  obtain ⟨hprim, hperiod⟩ := Primitives.primitive_criterion Ω f hΩ hf
  refine ⟨?_, fun F hF => Primitives.rectifiable_endpoint Ω f F hf hF⟩
  apply (hprim.trans hperiod).trans
  have agree (γ : PiecewiseC1Path) (hγ : γ.trace ⊆ Ω) :
      contourIntegral γ.path f = γ.integral f :=
    (RectifiableOps.piecewiseFormula γ f (hf.mono hγ)).2.1
  constructor
  · intro h γ hγ hc
    exact (agree γ hγ).trans (h γ hγ hc)
  · intro h γ hγ hc
    exact (agree γ hγ).symm.trans (h γ hγ hc)

end FourVolumeAnalysis.AN04.C01_02

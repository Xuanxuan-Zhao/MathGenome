import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.CycleDefs
import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch03.RectifiableStieltjes

noncomputable section
open Set D12Complex D12Complex.Stieltjes
namespace Specs.FourVolumeAnalysis.AN04.RectifiableOps

def meshIntegral_type : Prop :=
  ∀ (γ : ComplexPath), Rectifiable γ → ∀ (f : ℂ → ℂ), ContinuousOn f γ.trace →
    (∀ I : ℂ, HasIntegral γ.a γ.b (f ∘ γ) γ I ↔ I = contourIntegral γ f) ∧
    IsGreatest ((fun z => ‖f z‖) '' γ.trace) (sSup ((fun z => ‖f z‖) '' γ.trace)) ∧
    ‖contourIntegral γ f‖ ≤ (polygonalLength γ).toReal * sSup ((fun z => ‖f z‖) '' γ.trace)

def piecewiseFormula_type : Prop :=
  ∀ (γ : PiecewiseC1Path) (f : ℂ → ℂ), ContinuousOn f γ.trace →
    Rectifiable γ.path ∧ contourIntegral γ.path f = γ.integral f ∧
    contourIntegral γ.path f = ∫ t in γ.path.a..γ.path.b, f (γ t) * deriv γ t

def reversal_type : Prop :=
  ∀ (γ : ComplexPath), Rectifiable γ →
    ∃ η : ComplexPath, η.a = γ.a ∧ η.b = γ.b ∧
      η.toFun = (fun t => γ (γ.a + γ.b - t)) ∧ Rectifiable η ∧
      ∀ f : ℂ → ℂ, ContinuousOn f γ.trace → contourIntegral η f = -contourIntegral γ f

def concatenation_type : Prop :=
  ∀ (γ δ : ComplexPath), Rectifiable γ → Rectifiable δ → γ.target = δ.source →
    ∃ η : ComplexPath, η.a = γ.a ∧ η.b = γ.b + (δ.b - δ.a) ∧
      EqOn η γ (Icc γ.a γ.b) ∧
      EqOn η (fun t => δ (t - γ.b + δ.a)) (Icc γ.b η.b) ∧
      Rectifiable η ∧ ∀ f : ℂ → ℂ, ContinuousOn f γ.trace → ContinuousOn f δ.trace →
        contourIntegral η f = contourIntegral γ f + contourIntegral δ f

end Specs.FourVolumeAnalysis.AN04.RectifiableOps

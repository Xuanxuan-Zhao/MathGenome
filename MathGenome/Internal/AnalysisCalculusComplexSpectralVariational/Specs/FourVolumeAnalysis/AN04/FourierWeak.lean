import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.FourierPlane
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.WeakEquality

open MeasureTheory Complex
namespace FourVolumeAnalysis.AN04.Expected

/-- Independent L² inputs for ∂x, ∂y, ∂ and ∂̄, and an undifferentiated right side.
Signs and scalar coefficients can be absorbed in each input. -/
def fourierWeak : Prop :=
  ∀ p q f g h : PlaneL2,
    (∀ φ, IsPlaneTest Set.univ φ →
      -planePairing Set.univ p (fun z => fderiv ℝ φ z 1) -
       planePairing Set.univ q (fun z => fderiv ℝ φ z I) -
       planePairing Set.univ f (wirtinger φ) -
       planePairing Set.univ g (dbar φ) = planePairing Set.univ h φ) ↔
    ∀ᵐ ξ : ℂ ∂volume,
      2 * (Real.pi : ℂ) * I * ξ.re * planeFourier p ξ +
      2 * (Real.pi : ℂ) * I * ξ.im * planeFourier q ξ +
      (Real.pi : ℂ) * (I * ξ.re + ξ.im) * planeFourier f ξ +
      (Real.pi : ℂ) * (I * ξ.re - ξ.im) * planeFourier g ξ = planeFourier h ξ

end FourVolumeAnalysis.AN04.Expected

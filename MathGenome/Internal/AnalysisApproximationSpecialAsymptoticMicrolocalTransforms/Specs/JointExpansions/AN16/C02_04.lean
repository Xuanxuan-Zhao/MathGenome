import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.WeightCoordinates
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.VerticalIntegral

open MeasureTheory Set Filter Complex Topology
open Specs.JointExpansions.AN16

namespace JointExpansions.AN16

/-- The local integral test with prescribed left and right values. -/
def DiniAt (g : ℝ → ℂ) (u : ℝ) (a b : ℂ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ IntegrableOn
    (fun v => (‖g (u-v) - a‖ + ‖g (u+v) - b‖) / v) (Ioc 0 δ)

namespace Expected

def fourierDini : Prop :=
  ∀ (g : ℝ → ℂ) (u : ℝ) (a b : ℂ), Integrable g → DiniAt g u a b →
    Tendsto (fun R : ℝ => (2 * (Real.pi : ℂ))⁻¹ *
      ∫ ξ in -R..R, exp (I*u*ξ) * fourier g ξ) atTop (𝓝 ((a+b)/2))

def laplaceDini : Prop :=
  ∀ (c t : ℝ) (f : ℝ → ℂ) (a b : ℂ), LaplaceMem c 1 f → 0 < t →
    DiniAt ((Ioi 0).indicator (laplaceWeight c f)) t a b →
    Tendsto (fun R => truncatedVerticalIntegral c R (fun s => exp (s*t) * laplace f s))
      atTop (𝓝 (((a+b)/2) / ↑(Real.exp (-c*t))))

def laplaceDiniZero : Prop :=
  ∀ (c : ℝ) (f : ℝ → ℂ) (b : ℂ), LaplaceMem c 1 f →
    (∃ δ : ℝ, 0 < δ ∧ IntegrableOn (fun v => ‖laplaceWeight c f v - b‖ / v) (Ioc 0 δ)) →
    Tendsto (fun R => truncatedVerticalIntegral c R (laplace f)) atTop (𝓝 (b/2))

def mellinDini : Prop :=
  ∀ (c x : ℝ) (f : ℝ → ℂ) (a b : ℂ), MellinMem c 1 f → 0 < x →
    DiniAt (fun u => Real.exp (c*u) • f (Real.exp u)) (Real.log x) a b →
    Tendsto (fun R => truncatedVerticalIntegral c R (fun s => (x : ℂ) ^ (-s) * mellinTransform f s))
      atTop (𝓝 (((a+b)/2) / ↑(x ^ c)))

end Expected
end JointExpansions.AN16

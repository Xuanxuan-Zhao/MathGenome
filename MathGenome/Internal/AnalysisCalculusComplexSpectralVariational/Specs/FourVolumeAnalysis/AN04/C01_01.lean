import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch01.RealComplexDifferential
import Mathlib.Analysis.Calculus.ContDiff.Defs

open D12Complex Complex

namespace Specs.FourVolumeAnalysis.AN04

def differentiableAt_iff_complexLinear_type : Prop :=
  ∀ (f : ℂ → ℂ) (a : ℂ), DifferentiableAt ℂ f a ↔
    DifferentiableAt ℝ f a ∧
    ∀ c z : ℂ, fderiv ℝ f a (c * z) = c * fderiv ℝ f a z

def differentiableAt_iff_cauchyRiemann_type : Prop :=
  ∀ (f : ℂ → ℂ) (a : ℂ), DifferentiableAt ℝ f a →
    (DifferentiableAt ℂ f a ↔
      partialX (fun z => (f z).re) a = partialY (fun z => (f z).im) a ∧
      partialY (fun z => (f z).re) a = -partialX (fun z => (f z).im) a)

def deriv_and_det_of_cauchyRiemann_type : Prop :=
  ∀ (f : ℂ → ℂ) (a : ℂ), DifferentiableAt ℝ f a →
    (partialX (fun z => (f z).re) a = partialY (fun z => (f z).im) a ∧
      partialY (fun z => (f z).re) a = -partialX (fun z => (f z).im) a) →
    deriv f a = (partialX (fun z => (f z).re) a : ℂ) + I * partialX (fun z => (f z).im) a ∧
    LinearMap.det (fderiv ℝ f a).toLinearMap = ‖deriv f a‖ ^ 2

def holomorphicOn_iff_cauchyRiemann_type : Prop :=
  ∀ (U : Set ℂ) (f : ℂ → ℂ), IsOpen U → ContDiffOn ℝ 1 f U →
    (HolomorphicOn U f ↔ ∀ a ∈ U,
      partialX (fun z => (f z).re) a = partialY (fun z => (f z).im) a ∧
      partialY (fun z => (f z).re) a = -partialX (fun z => (f z).im) a)

end Specs.FourVolumeAnalysis.AN04

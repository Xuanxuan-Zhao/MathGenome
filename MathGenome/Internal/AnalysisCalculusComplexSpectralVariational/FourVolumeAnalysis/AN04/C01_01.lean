import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.C01_01
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch01.RealComplexDifferential

open D12Complex Complex

namespace FourVolumeAnalysis.AN04

theorem differentiableAt_iff_complexLinear :
  ∀ (f : ℂ → ℂ) (a : ℂ), DifferentiableAt ℂ f a ↔
    DifferentiableAt ℝ f a ∧
    ∀ c z : ℂ, fderiv ℝ f a (c * z) = c * fderiv ℝ f a z := by
  intro f a
  exact (complexDifferentiableAt_iff f a).symm.trans
    (complexDifferentiableAt_iff_real_complexLinear f a)

theorem differentiableAt_iff_cauchyRiemann :
  ∀ (f : ℂ → ℂ) (a : ℂ), DifferentiableAt ℝ f a →
    (DifferentiableAt ℂ f a ↔
      partialX (fun z => (f z).re) a = partialY (fun z => (f z).im) a ∧
      partialY (fun z => (f z).re) a = -partialX (fun z => (f z).im) a) := by
  intro f a hf
  exact (complexDifferentiableAt_iff f a).symm.trans (complexDifferentiableAt_iff_CR f a hf)

theorem deriv_and_det_of_cauchyRiemann :
  ∀ (f : ℂ → ℂ) (a : ℂ), DifferentiableAt ℝ f a →
    (partialX (fun z => (f z).re) a = partialY (fun z => (f z).im) a ∧
      partialY (fun z => (f z).re) a = -partialX (fun z => (f z).im) a) →
    deriv f a = (partialX (fun z => (f z).re) a : ℂ) + I * partialX (fun z => (f z).im) a ∧
    LinearMap.det (fderiv ℝ f a).toLinearMap = ‖deriv f a‖ ^ 2 := by
  intro f a hf h
  obtain ⟨hc, _, he, _⟩ := complexDerivative_CR_formulas f a hf h.1 h.2
  refine ⟨he, ?_⟩
  rw [he]
  exact (realDifferential_det f _ a hc).1

theorem holomorphicOn_iff_cauchyRiemann :
  ∀ (U : Set ℂ) (f : ℂ → ℂ), IsOpen U → ContDiffOn ℝ 1 f U →
    (HolomorphicOn U f ↔ ∀ a ∈ U,
      partialX (fun z => (f z).re) a = partialY (fun z => (f z).im) a ∧
      partialY (fun z => (f z).re) a = -partialX (fun z => (f z).im) a) := by
  intro U f hU hf
  have hd := hf.differentiableOn_one
  have criterion := fun a (ha : a ∈ U) =>
    differentiableAt_iff_cauchyRiemann f a (hd.differentiableAt (hU.mem_nhds ha))
  exact ⟨fun h a ha => (criterion a ha).mp (h.2 a ha),
    fun h => ⟨hU, fun a ha => (criterion a ha).mpr (h a ha)⟩⟩

end FourVolumeAnalysis.AN04
